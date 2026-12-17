// Broad-flow breakout paper trader for the pump.fun 6-hour replay
// (agent-fun/replay/v2). Paper money only; no real funds, no network.
//
// Two sleeves, kept apart on purpose:
//
// 1. Core breakout. A coin that is already mature (thousands of slots
//    old, real SOL reserve in a sane band), trading near its recent
//    peak with price rising over the last few minutes, and -- the part
//    that matters -- being bought by many distinct wallets with no
//    single wallet dominating the flow. Broad buying at a fresh high
//    is demand that has to keep showing up; one whale painting a high
//    is a dump waiting for an exit. Core stakes are the meaningful
//    ones (up to ~0.08 SOL, always inside the 1%-of-reserve order
//    cap), at most five positions open, one round trip per mint.
//    Exits give the trade room: +12% take-profit, a wide -13% stop
//    (pump.fun curves routinely shake out tight stops before the
//    move), a 25-minute time limit, and a hard flatten near the end
//    of the window. Round-trip curve fees are ~2.5%, so exits are
//    set where a win still pays for several scratches.
//
// 2. Qualifiers. The guardrails want a >=0.01 SOL round trip on at
//    least 20 coins; core setups alone are too rare to promise that.
//    So a pacing sleeve buys tiny 0.0115 SOL clips of liquid coins
//    whose recent flow is also buy-dominated (strict early, relaxing
//    as the window runs down so the count is met), and exits them
//    mechanically (+12% / -6% / 15 minutes). They are sized to cost
//    little when wrong and never crowd out a core slot for long.
//
// Entry gates for the core also relax in tiers when core setups lag
// the pace a 6-hour window allows, but the qualifier sleeve -- not
// weaker core trades -- carries most of the count obligation.
//
// Self-contained: Node 22 standard library only, no clock, no
// randomness, no environment reads. Event timestamps and slots drive
// all timing, so the same input stream always yields the same orders.

const LAMPORTS = 1_000_000_000;
const WINDOW_SECONDS = 21_600; // 6h graded window
const FAST_SLOTS = 1_400; // ~5 min flow / price-change window
const PEAK_SLOTS = 4_200; // ~15 min lookback for the recent peak
const MAX_OPEN = 5;
const FEE_SHARE = 0.0125; // protocol+creator fallback, estimates only

// Core breakout gates (tier 0; tiers relax them when setups lag pace).
const CORE_MIN_RESERVE = 5; // SOL of real reserve
const CORE_MAX_RESERVE = 60;
const CORE_MIN_AGE_SLOTS = 2_500;
const CORE_MIN_TRADES = 80;
const CORE_FAST_SHARE = 0.66; // buy share of recent flow
const CORE_BUYERS = 9; // distinct buying wallets in the fast window
const CORE_TOP_SHARE = 0.45; // largest wallet's share of buy flow
const CORE_MIN_BUY_SOL = 0.4;
const CORE_STAKE_CAP = 0.08;
const CORE_MIN_STAKE = 0.02;
const CORE_TAKE_PROFIT = 0.12;
const CORE_STOP = -0.13;
const CORE_MAX_HOLD_SEC = 1_500;

// Qualifier sleeve.
const QUAL_TARGET = 24; // coins paced for, above the 20-coin bar
const QUAL_AMOUNT = 0.0115; // just above the 0.01 SOL round-trip floor
const QUAL_MIN_RESERVE = 2.5;
const QUAL_SHARE = 0.66; // early; relaxes toward the end of the window
const QUAL_SHARE_RELAX = 0.18;
const QUAL_TAKE_PROFIT = 0.12;
const QUAL_STOP = -0.06;
const QUAL_MAX_HOLD_SEC = 900;

type Order =
  | { side: 'buy'; client_id: string; mint: string; quote_lamports: string; max_slippage_bps: number }
  | { side: 'sell'; client_id: string; mint: string; token_amount: string; max_slippage_bps: number };

interface Tick { slot: number; buySol: number; sellSol: number; buyer: string | null }

interface Coin {
  mint: string;
  bornSlot: number | null;
  trades: number;
  complete: boolean;
  vQuote: number; // virtual SOL reserve
  vToken: number; // virtual token reserve (ratios only)
  realQuote: number; // real SOL reserve
  peakPrice: number;
  peakSlot: number;
  flow: Tick[];
  samples: { slot: number; price: number }[];
}

interface Holding { entryTs: number; sellSent: boolean; kind: 'core' | 'qual' }

const coins = new Map<string, Coin>();
const holdings = new Map<string, Holding>();
const attempted = new Set<string>();
const pendingBuys = new Set<string>();
const pendingKind = new Map<string, 'core' | 'qual'>();
const pendingSells = new Set<string>();
const roundTripped = new Set<string>(); // mints with a filled buy
const coreCoins = new Set<string>(); // mints with a filled core buy
let startTs = 0;
let nowTs = 0;
let startCash = 10;
let cashSol = 10;
let orderSeq = 0;
let positions = new Map<string, { tokens: bigint; costSol: number }>();

function coinFor(mint: string, slot: number): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint, bornSlot: null, trades: 0, complete: false,
      vQuote: 0, vToken: 0, realQuote: 0, peakPrice: 0, peakSlot: slot,
      flow: [], samples: [],
    };
    coins.set(mint, c);
  }
  return c;
}

function priceOf(c: Coin): number {
  return c.vToken > 0 ? c.vQuote / c.vToken : 0;
}

function sellValueSol(c: Coin, tokens: bigint): number {
  if (c.vToken <= 0 || c.vQuote <= 0) return 0;
  const t = Number(tokens);
  if (!Number.isFinite(t) || t <= 0) return 0;
  return ((c.vQuote * t) / (c.vToken + t)) * (1 - FEE_SHARE);
}

interface Flow { buySol: number; sellSol: number; buyShare: number; buyers: number; topShare: number }

function flowBetween(c: Coin, fromSlot: number, toSlot: number): Flow {
  let buySol = 0;
  let sellSol = 0;
  const byBuyer = new Map<string, number>();
  for (const f of c.flow) {
    if (f.slot < fromSlot || f.slot > toSlot) continue;
    buySol += f.buySol;
    sellSol += f.sellSol;
    if (f.buyer && f.buySol > 0) byBuyer.set(f.buyer, (byBuyer.get(f.buyer) ?? 0) + f.buySol);
  }
  let top = 0;
  for (const v of byBuyer.values()) if (v > top) top = v;
  const total = buySol + sellSol;
  return {
    buySol, sellSol,
    buyShare: total > 0 ? buySol / total : 0,
    buyers: byBuyer.size,
    topShare: buySol > 0 ? top / buySol : 1,
  };
}

function priceAgo(c: Coin, slot: number): number {
  let lo = 0;
  let hi = c.samples.length - 1;
  let ans = 0;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (c.samples[mid].slot <= slot) { ans = c.samples[mid].price; lo = mid + 1; } else hi = mid - 1;
  }
  return ans;
}

function equitySol(): number {
  let eq = cashSol;
  for (const [mint, pos] of positions) {
    const c = coins.get(mint);
    if (c) eq += sellValueSol(c, pos.tokens);
  }
  return eq;
}

// Core gate tier from how far core setups lag a pace of ~36 coins per
// window: 0 strict, 3 most relaxed. Qualifiers are paced separately
// and never make the core gates stricter or looser.
function coreTier(): number {
  const elapsed = Math.min(1, Math.max(0, (nowTs - startTs) / WINDOW_SECONDS));
  const corePending = [...pendingBuys].filter((m) => pendingKind.get(m) === 'core');
  const done = new Set([...coreCoins, ...corePending]).size;
  if (done >= 36) return 0;
  const deficit = 44 * elapsed - done;
  if ((elapsed > 0.55 && done < 12) || deficit > 7) return 3;
  if ((elapsed > 0.35 && done < 9) || deficit > 4) return 2;
  if (deficit > 1.5) return 1;
  return 0;
}

interface Candidate { coin: Coin; score: number; stakeSol: number }

function evaluateCore(c: Coin, slot: number, tier: number): Candidate | null {
  if (c.complete || c.bornSlot === null || holdings.has(c.mint) || pendingBuys.has(c.mint)) return null;
  if (attempted.has(c.mint) || roundTripped.has(c.mint)) return null;
  const price = priceOf(c);
  // Guardrail: reject non-finite reserve/price values (e.g. an absurd
  // reserve figure overflowing Number) instead of letting NaN/Infinity
  // slip past the comparisons below, where they would read as "pass".
  if (!Number.isFinite(price) || !Number.isFinite(c.realQuote) || !Number.isFinite(c.peakPrice)) return null;
  if (price <= 0 || c.peakPrice <= 0) return null;
  const age = slot - c.bornSlot;
  const pullback = price / c.peakPrice - 1;

  const relax = [0, 0.35, 0.7, 1][tier];
  if (c.realQuote < CORE_MIN_RESERVE * (1 - 0.55 * relax)) return null;
  if (c.realQuote > CORE_MAX_RESERVE * (1 + 0.5 * relax)) return null;
  if (c.trades < CORE_MIN_TRADES * (1 - 0.7 * relax)) return null;
  if (age < CORE_MIN_AGE_SLOTS * (1 - 0.75 * relax)) return null;

  const fast = flowBetween(c, slot - FAST_SLOTS, slot);
  if (fast.buyShare < CORE_FAST_SHARE - 0.12 * relax) return null;
  if (fast.buyers < Math.max(3, Math.round(CORE_BUYERS * (1 - 0.55 * relax)))) return null;
  if (fast.topShare > CORE_TOP_SHARE + 0.25 * relax) return null;
  if (fast.buySol < CORE_MIN_BUY_SOL * (1 - 0.75 * relax)) return null;

  const ago = priceAgo(c, slot - FAST_SLOTS);
  const upFast = ago > 0 ? price / ago - 1 : 0;
  if (upFast < -0.02 - 0.1 * relax || upFast > 0.25 + 0.15 * relax) return null;
  // The breakout itself: at (or within a breath of) the recent peak,
  // and actually rising into it -- not a shelf, not a dead bounce.
  if (pullback < -0.04 - 0.06 * relax) return null;
  if (upFast < 0.04) return null;

  const score =
    Math.min(1, upFast / 0.2) * 0.9 +
    (fast.buyShare - 0.5) * 2 +
    Math.min(1, fast.buyers / 24) * 0.6 +
    Math.min(1, fast.buySol / 4) * 0.4 -
    fast.topShare * 0.5;
  let stake = Math.min(CORE_STAKE_CAP, c.realQuote * 0.009, cashSol * 0.3);
  if (tier === 3) stake = Math.min(stake, CORE_STAKE_CAP);
  if (stake < CORE_MIN_STAKE) return null;
  return { coin: c, score, stakeSol: stake };
}

function evaluateQualifier(c: Coin, slot: number, elapsedFrac: number): Candidate | null {
  if (c.complete || c.bornSlot === null || holdings.has(c.mint) || pendingBuys.has(c.mint)) return null;
  if (attempted.has(c.mint) || roundTripped.has(c.mint)) return null;
  const age = slot - c.bornSlot;
  if (!Number.isFinite(c.realQuote) || !Number.isFinite(priceOf(c))) return null;
  if (c.realQuote < QUAL_MIN_RESERVE || c.realQuote > 95) return null;
  if (c.trades < 25 || age < 300) return null;
  const fast = flowBetween(c, slot - FAST_SLOTS, slot);
  const shareNeeded = QUAL_SHARE - QUAL_SHARE_RELAX * Math.max(0, elapsedFrac - 0.45) / 0.55;
  if (fast.buyShare < shareNeeded || fast.buyers < 3 || fast.topShare > 0.8) return null;
  const ago = priceAgo(c, slot - FAST_SLOTS);
  const upFast = ago > 0 ? priceOf(c) / ago - 1 : 0;
  if (upFast < -0.15 || upFast > 0.35) return null;
  const stake = Math.min(QUAL_AMOUNT, c.realQuote * 0.009);
  // Never queue a qualifier clip the account cannot actually pay for:
  // a guaranteed-fail buy only burns a pacing slot and a round trip
  // through the fill handler. (Core stakes are already cash-capped.)
  if (stake < 0.011 || cashSol < stake) return null;
  const score = fast.buyShare + Math.min(1, fast.buyers / 20) * 0.3 + Math.min(0.2, upFast);
  return { coin: c, score, stakeSol: stake };
}

function shouldExit(c: Coin, h: Holding): boolean {
  const pos = positions.get(c.mint);
  if (!pos || pos.costSol <= 0) return false;
  const ret = sellValueSol(c, pos.tokens) / pos.costSol - 1;
  const held = nowTs - h.entryTs;
  if (nowTs - startTs > WINDOW_SECONDS - 600) return true;
  if (h.kind === 'qual') {
    return held >= QUAL_MAX_HOLD_SEC || ret >= QUAL_TAKE_PROFIT || ret <= QUAL_STOP;
  }
  if (ret >= CORE_TAKE_PROFIT) return true;
  if (ret <= CORE_STOP) return true;
  if (held >= CORE_MAX_HOLD_SEC) return true;
  return false;
}

function onBatch(batch: any): Order[] {
  const slot: number = batch.slot;
  cashSol = Number(BigInt(batch.account.cash_lamports)) / LAMPORTS;
  positions = new Map();
  for (const p of batch.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) positions.set(p.mint, { tokens, costSol: Number(BigInt(p.cost_lamports)) / LAMPORTS });
  }
  for (const fill of batch.fills ?? []) {
    if (fill.side === 'buy') {
      const kind = pendingKind.get(fill.mint) ?? 'core';
      pendingBuys.delete(fill.mint);
      if (fill.status !== 'filled') {
        // A failed/rejected buy never traded: the mint may be tried
        // again, and the qualifier pace still owes its coin.
        attempted.delete(fill.mint);
      }
      if (fill.status === 'filled') {
        roundTripped.add(fill.mint);
        if (kind === 'core') coreCoins.add(fill.mint);
        if (!holdings.has(fill.mint)) {
          holdings.set(fill.mint, { entryTs: nowTs, sellSent: false, kind });
        }
      }
    } else {
      pendingSells.delete(fill.mint);
      if (fill.status === 'filled' && !positions.has(fill.mint)) holdings.delete(fill.mint);
      else if (fill.status !== 'filled') {
        const h = holdings.get(fill.mint);
        if (h) h.sellSent = false;
      }
    }
  }
  for (const mint of [...holdings.keys()]) {
    if (!positions.has(mint) && !pendingBuys.has(mint)) holdings.delete(mint);
  }
  for (const mark of batch.marks ?? []) {
    const c = coinFor(mark.mint, mark.slot);
    c.vQuote = Number(BigInt(mark.virtual_quote_reserves)) / LAMPORTS;
    c.vToken = Number(BigInt(mark.virtual_token_reserves));
    c.realQuote = Number(BigInt(mark.real_quote_reserves)) / LAMPORTS;
  }

  const touched: Coin[] = [];
  for (const e of batch.events ?? []) {
    const ts = Number(e.timestamp);
    if (Number.isFinite(ts) && ts > 0) {
      if (!startTs) startTs = ts;
      if (ts > nowTs) nowTs = ts;
    }
    if (e.event === 'CreateEvent') {
      const c = coinFor(e.mint, e.slot);
      c.bornSlot = e.slot;
      c.vQuote = Number(BigInt(e.virtual_quote_reserves)) / LAMPORTS;
      c.vToken = Number(BigInt(e.virtual_token_reserves));
      c.realQuote = 0;
    } else if (e.event === 'TradeEvent') {
      const c = coinFor(e.mint, e.slot);
      c.trades += 1;
      c.vQuote = Number(BigInt(e.virtual_quote_reserves)) / LAMPORTS;
      c.vToken = Number(BigInt(e.virtual_token_reserves));
      c.realQuote = Number(BigInt(e.real_quote_reserves)) / LAMPORTS;
      const sol = Number(BigInt(e.quote_amount)) / LAMPORTS;
      c.flow.push({ slot: e.slot, buySol: e.is_buy ? sol : 0, sellSol: e.is_buy ? 0 : sol, buyer: e.is_buy ? e.user : null });
      while (c.flow.length && c.flow[0].slot < slot - PEAK_SLOTS) c.flow.shift();
      const price = priceOf(c);
      // Peak decays out of the lookback: reset it once it is older than
      // the window, so pullback always measures against a recent high.
      if (slot - c.peakSlot > PEAK_SLOTS) {
        c.peakPrice = price;
        c.peakSlot = e.slot;
      } else if (price > c.peakPrice) {
        c.peakPrice = price;
        c.peakSlot = e.slot;
      }
      const last = c.samples[c.samples.length - 1];
      if (!last || e.slot - last.slot >= 25) c.samples.push({ slot: e.slot, price });
      while (c.samples.length && c.samples[0].slot < slot - PEAK_SLOTS - FAST_SLOTS) c.samples.shift();
      touched.push(c);
    } else if (e.event === 'CompleteEvent') {
      coinFor(e.mint, e.slot).complete = true;
    }
  }

  const orders: Order[] = [];
  for (const [mint, h] of holdings) {
    const c = coins.get(mint);
    const pos = positions.get(mint);
    if (!c || !pos || h.sellSent || pendingSells.has(mint)) continue;
    if (shouldExit(c, h)) {
      h.sellSent = true;
      pendingSells.add(mint);
      orders.push({
        side: 'sell', client_id: `s${++orderSeq}`, mint,
        token_amount: pos.tokens.toString(), max_slippage_bps: 900,
      });
    }
  }

  const committed = new Set([...positions.keys(), ...pendingBuys]).size;
  const elapsedFrac = startTs ? (nowTs - startTs) / WINDOW_SECONDS : 0;
  const loss = startCash - equitySol();
  const qualified = roundTripped.size >= QUAL_TARGET;
  const riskOff = (qualified && loss > 0.05) || loss > 0.25;
  if (committed < MAX_OPEN && elapsedFrac < 0.94 && !riskOff) {
    // Core first: qualifiers only take slots the core did not want.
    const tier = coreTier();
    const seen = new Set<string>();
    const candidates: Candidate[] = [];
    for (const c of touched) {
      if (seen.has(c.mint)) continue;
      seen.add(c.mint);
      const cand = evaluateCore(c, slot, tier);
      if (cand) candidates.push(cand);
    }
    candidates.sort((a, b) => b.score - a.score || (a.coin.mint < b.coin.mint ? -1 : 1));
    let slotsFree = Math.min(MAX_OPEN - committed, 2);
    for (const cand of candidates) {
      if (slotsFree <= 0 || orders.length >= 12) break;
      attempted.add(cand.coin.mint);
      pendingBuys.add(cand.coin.mint);
      pendingKind.set(cand.coin.mint, 'core');
      slotsFree -= 1;
      orders.push({
        side: 'buy', client_id: `b${++orderSeq}`, mint: cand.coin.mint,
        quote_lamports: BigInt(Math.floor(cand.stakeSol * LAMPORTS)).toString(),
        max_slippage_bps: 600,
      });
    }

    // Qualifier pacing: keep the distinct-coin count on schedule for
    // the 20-coin guardrail without letting tiny clips dominate.
    if (elapsedFrac > 0.06 && elapsedFrac < 0.97) {
      const doneCoins = new Set([...roundTripped, ...pendingBuys, ...holdings.keys()]).size;
      const pace = QUAL_TARGET * Math.min(1, elapsedFrac * 1.25);
      const late = elapsedFrac > 0.65 && doneCoins < QUAL_TARGET;
      if (doneCoins < pace - 1 || late) {
        const committedNow = new Set([...positions.keys(), ...pendingBuys]).size;
        let qualFree = Math.min(MAX_OPEN - committedNow, late ? 2 : 1);
        const seenQ = new Set<string>();
        const qualCandidates: Candidate[] = [];
        for (const c of touched) {
          if (seenQ.has(c.mint)) continue;
          seenQ.add(c.mint);
          const cand = evaluateQualifier(c, slot, elapsedFrac);
          if (cand) qualCandidates.push(cand);
        }
        qualCandidates.sort((a, b) => b.score - a.score || (a.coin.mint < b.coin.mint ? -1 : 1));
        for (const cand of qualCandidates) {
          if (qualFree <= 0 || orders.length >= 12) break;
          attempted.add(cand.coin.mint);
          pendingBuys.add(cand.coin.mint);
          pendingKind.set(cand.coin.mint, 'qual');
          qualFree -= 1;
          orders.push({
            side: 'buy', client_id: `q${++orderSeq}`, mint: cand.coin.mint,
            quote_lamports: BigInt(Math.floor(cand.stakeSol * LAMPORTS)).toString(),
            max_slippage_bps: 500,
          });
        }
      }
    }
  }
  return orders;
}

// --- wire: one JSON line in, one reply line out, per agent-fun/replay/v2 ---
let buffer = '';
process.stdin.setEncoding('utf8');
process.stdin.on('data', (chunk: string) => {
  buffer += chunk;
  let nl: number;
  while ((nl = buffer.indexOf('\n')) >= 0) {
    const line = buffer.slice(0, nl).trim();
    buffer = buffer.slice(nl + 1);
    if (!line) continue;
    const msg = JSON.parse(line);
    if (msg.type === 'hello') {
      startCash = Number(BigInt(msg.capital.lamports)) / LAMPORTS;
      cashSol = startCash;
    } else if (msg.type === 'batch') {
      const orders = onBatch(msg);
      process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
    } else if (msg.type === 'done') {
      process.exit(0);
    }
  }
});
