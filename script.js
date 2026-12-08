'use strict';

/* ==========================================================================
   ОРБИТАЛЬНОЕ СБЛИЖЕНИЕ — симулятор стыковки
   Физика: линеаризованные уравнения Хилла–Клохесси–Уилтшира (HCW) в орбитальной
   системе координат цели (круговая орбита):
     R (x) — по радиусу, вверх от Земли
     V (y) — вдоль орбиты, по направлению движения
     N (z) — по нормали к плоскости орбиты
   Движение между импульсами считается точным аналитическим решением,
   поэтому оно устойчиво при любом ускорении времени.
   ========================================================================== */

/* ============================ 1. КОНСТАНТЫ И МАТЕМАТИКА ============================ */
const MU = 3.986004418e14;      // гравитационный параметр Земли, м³/с²
const R_E = 6371000;            // радиус Земли, м
const TAU = Math.PI * 2;
const PORT_OFFSET = 8;          // порт стыковки в 8 м от центра цели
const HULL_R = 4;               // радиус корпуса цели (столкновение), м
const HAZARD_R = 25;            // радиус опасной зоны вокруг мусора, м
const WAYPOINTS = [1000, 300, 100, 30, 12]; // точки на оси порта (м от порта)
const WARPS = [1, 10, 50, 200, 1000];
const TRAIL_DT = 5;             // интервал записи следа, с

const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const V = {
  add: (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
  sub: (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]],
  mul: (a, k) => [a[0] * k, a[1] * k, a[2] * k],
  dot: (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2],
  len: (a) => Math.hypot(a[0], a[1], a[2]),
  cross: (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]],
  norm: (a) => { const l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }
};

function mulberry32(a) {
  return function () {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const p2 = (n) => (n < 10 ? '0' : '') + n;
function fmtTime(s) {
  s = Math.max(0, Math.round(s));
  const h = Math.floor(s / 3600), m = Math.floor((s % 3600) / 60), sec = s % 60;
  return h > 0 ? h + ':' + p2(m) + ':' + p2(sec) : p2(m) + ':' + p2(sec);
}
function fmtDist(m) {
  const a = Math.abs(m);
  if (a >= 10000) return (m / 1000).toFixed(1) + ' км';
  if (a >= 1000) return (m / 1000).toFixed(2) + ' км';
  if (a >= 100) return m.toFixed(0) + ' м';
  if (a >= 10) return m.toFixed(1) + ' м';
  return m.toFixed(2) + ' м';
}
function fmtSpeed(v) {
  const a = Math.abs(v);
  return (a >= 10 ? v.toFixed(1) : a >= 1 ? v.toFixed(2) : v.toFixed(3)) + ' м/с';
}
function fmtCoord(v) {
  const a = Math.abs(v);
  return (v < 0 ? '−' : '+') + a.toFixed(a >= 1000 ? 0 : a >= 100 ? 1 : 2);
}

/* Точное решение HCW за время t. Состояние: [x, y, z, vx, vy, vz] */
function cwPropagate(st, n, t) {
  const nt = n * t, s = Math.sin(nt), c = Math.cos(nt);
  const x0 = st[0], y0 = st[1], z0 = st[2], u0 = st[3], v0 = st[4], w0 = st[5];
  return [
    (4 - 3 * c) * x0 + (s / n) * u0 + (2 / n) * (1 - c) * v0,
    6 * (s - nt) * x0 + y0 - (2 / n) * (1 - c) * u0 + ((4 * s - 3 * nt) / n) * v0,
    c * z0 + (s / n) * w0,
    3 * n * s * x0 + c * u0 + 2 * s * v0,
    -6 * n * (1 - c) * x0 - 2 * s * u0 + (4 * c - 3) * v0,
    -n * s * z0 + c * w0
  ];
}

/* Скорость, которую нужно иметь сейчас, чтобы через T секунд оказаться в точке rf */
function cwTarget(r0, n, T, rf) {
  const nt = n * T, s = Math.sin(nt), c = Math.cos(nt);
  if (Math.abs(s) < 0.12) return null;
  const bx = rf[0] - (4 - 3 * c) * r0[0];
  const by = rf[1] - (6 * (s - nt) * r0[0] + r0[1]);
  const bz = rf[2] - c * r0[2];
  const a11 = s / n, a12 = 2 * (1 - c) / n, a21 = -2 * (1 - c) / n, a22 = (4 * s - 3 * nt) / n;
  const det = a11 * a22 - a12 * a21;
  if (!(Math.abs(det) > 1e-3)) return null;
  return [(a22 * bx - a12 * by) / det, (-a21 * bx + a11 * by) / det, bz / (s / n)];
}

/* ============================ 2. СЦЕНАРИИ ============================ */
const SCENARIOS = [
  { id: 'vbar', title: '1. Учебный: подход по V-bar', axis: 'V', alt: 400, x: 0, y: -3000, z: 0, drift: 'free', err: 1, mult: 1, fuelK: 1.5,
    desc: 'Аппарат летит позади цели на той же орбите. Классический подход вдоль орбиты: серия переходов через точки 1000 → 300 → 100 → 30 → 12 м и касание порта.' },
  { id: 'phase', title: '2. Фазирование: дрейф с нижней орбиты', axis: 'V', alt: 420, x: -250, y: -5000, z: 0, drift: 'drift', err: 1.5, mult: 1.4, fuelK: 1.4,
    desc: 'Аппарат ниже цели и без коррекции обгоняет её (нижняя орбита короче). Нужно изменить орбиту, погасить дрейф и только потом сближаться.' },
  { id: 'rbar', title: '3. R-bar: подход снизу', axis: 'R', alt: 400, x: -450, y: 0, z: 0, drift: 'free', err: 1, mult: 1.5, fuelK: 1.8,
    desc: 'Порт смотрит в надир, подход идёт по радиусу снизу. Здесь «стоять» на месте нельзя: орбитальная динамика сносит аппарат вдоль орбиты, поэтому нужны частые коррекции.' },
  { id: 'out', title: '4. Выход из плоскости орбиты', axis: 'V', alt: 400, x: 0, y: -2500, z: 700, drift: 'free', err: 1.5, mult: 1.3, fuelK: 1.5,
    desc: 'Аппарат смещён на 700 м по нормали (N) и колеблется поперёк орбиты. Боковое смещение гасится импульсами по оси N.' },
  { id: 'debris', title: '5. Космический мусор на трассе', axis: 'V', alt: 400, x: 0, y: -3000, z: 0, drift: 'free', err: 1, mult: 1.8, fuelK: 2.2,
    debris: [{ frac: 0.32, off: [6, 5, 3], vel: [0.1, 0.35, -0.15] }, { frac: 0.62, off: [0, 38, 22], vel: [0, -0.2, 0.1] }],
    desc: 'Обломок пересекает штатную траекторию подхода. Автопилот мусор не видит: выключите его, остановитесь (СТОП), дождитесь прохода и продолжайте. Зона опасности — 25 м.' }
];

/* ============================ 3. ФИЗИЧЕСКАЯ МОДЕЛЬ И ИГРОВАЯ ЛОГИКА ============================ */
class Sim {
  constructor(cfg) {
    this.cfg = cfg;
    this.a = R_E + cfg.alt * 1000;
    this.n = Math.sqrt(MU / Math.pow(this.a, 3));
    this.period = TAU / this.n;
    this.axis = cfg.axisKey === 'R' ? [-1, 0, 0] : [0, -1, 0];
    this.port = V.mul(this.axis, PORT_OFFSET);
    const vy0 = cfg.drift === 'free' ? -2 * this.n * cfg.x0 : 0;
    this.st0 = [cfg.x0, cfg.y0, cfg.z0, 0, vy0, 0];
    this.st = this.st0.slice();
    this.t = 0;
    this.fuel = cfg.fuel;
    this.fuelUsed = 0;
    this.status = 'ready';      // ready | running | done
    this.result = null;
    this.par = 0;
    this.rng = mulberry32(cfg.seed | 0);
    this.queue = [];
    this.burns = [];
    this.events = [];
    this.trail = [[0, cfg.x0, cfg.y0, cfg.z0]];
    this.lastTrail = 0;
    this.usedAuto = false;
    this.debris = (cfg.debris || []).map((s) => ({ st: s.slice() }));
    this.auto = { on: false, leg: null };
    this.startDist = this.geom().d;
    this.lostDist = Math.max(30000, this.startDist * 4);
    this.orb0 = this.orbitInfo();
  }

  start() { this.status = 'running'; }
  notify(text, kind) { this.events.push({ type: 'msg', text, kind: kind || '' }); }
  randn() {
    let u = 0;
    while (u === 0) u = this.rng();
    const v = this.rng();
    return clamp(Math.sqrt(-2 * Math.log(u)) * Math.cos(TAU * v), -3, 3);
  }

  /* Геометрия сближения относительно порта и его оси */
  geom() {
    const st = this.st;
    const r = [st[0], st[1], st[2]], v = [st[3], st[4], st[5]];
    const rp = V.sub(r, this.port);
    const d = V.len(rp);
    const along = V.dot(rp, this.axis);
    const lat = Math.sqrt(Math.max(0, d * d - along * along));
    const angle = Math.atan2(lat, along) * 180 / Math.PI;
    const closing = d > 1e-6 ? -V.dot(v, rp) / d : 0;
    return { r, v, rp, d, along, lat, angle, closing, speed: V.len(v), rc: V.len(r) };
  }

  /* Параметры собственной орбиты аппарата (из относительного движения) */
  orbitInfo() {
    const s = this.st, n = this.n;
    const da = 4 * s[0] + 2 * s[4] / n;                    // разность больших полуосей
    const A = Math.hypot(3 * s[0] + 2 * s[4] / n, s[3] / n); // амплитуда колебаний по радиусу
    const Az = Math.hypot(s[2], s[5] / n);                  // амплитуда вне плоскости
    const alt = this.cfg.alt * 1000;
    return {
      da, A, Az,
      perigee: alt + da - A,
      apogee: alt + da + A,
      period: this.period * (1 + 1.5 * da / this.a),
      drift: -3 * Math.PI * da
    };
  }

  /* Импульсный манёвр с ошибкой исполнения (величина и направление) */
  applyBurn(dv, kind) {
    if (this.fuel <= 1e-9) { this.notify('Запас Δv исчерпан', 'bad'); return null; }
    const m = V.len(dv);
    if (m < 1e-9) return [0, 0, 0];
    let cmd = dv;
    if (m > this.fuel) { cmd = V.mul(dv, this.fuel / m); this.notify('Не хватает Δv: импульс урезан', 'warn'); }
    let act = cmd;
    const e = this.cfg.errPct / 100;
    if (e > 0) {
      const mm = V.len(cmd);
      act = V.mul(cmd, 1 + e * this.randn());
      act = V.add(act, [this.randn() * mm * e * 0.7, this.randn() * mm * e * 0.7, this.randn() * mm * e * 0.7]);
    }
    let am = V.len(act);
    if (am > this.fuel) { act = V.mul(act, this.fuel / am); am = this.fuel; }
    this.st[3] += act[0]; this.st[4] += act[1]; this.st[5] += act[2];
    this.fuel -= am;
    this.fuelUsed += am;
    this.trail.push([this.t, this.st[0], this.st[1], this.st[2]]);
    const rec = { t: this.t, kind, cmd, act, mag: am, fuel: this.fuel };
    this.burns.push(rec);
    this.events.push({ type: 'burn', rec });
    return act;
  }

  /* Расчёт перелёта в точку wp за T секунд (T подбирается, если задача вырождена) */
  solveTransfer(wp, T) {
    const g = this.geom();
    for (let k = 0; k < 6; k++) {
      const vr = cwTarget(g.r, this.n, T, wp);
      if (vr) return { T, v: vr };
      T *= 0.85;
    }
    return null;
  }

  /* ---- Автопилот: серия переходов между точками удержания ---- */
  setAuto(on) { this.auto.on = !!on; this.auto.leg = null; }

  chooseWp() {
    const d = this.geom().d;
    for (let i = 0; i < WAYPOINTS.length; i++) if (WAYPOINTS[i] < 0.85 * d) return i;
    return WAYPOINTS.length;
  }

  legTime(distLeg, dMid, last) {
    let v = 0.05 + 0.0012 * dMid;
    if (last) v = Math.min(v, 0.5 * this.cfg.vMax);
    v = clamp(v, 0.02, 4);
    return clamp(distLeg / v, 45, 0.4 * this.period);
  }

  autoStartLeg(idx) {
    const a = this.auto, g = this.geom();
    const last = idx >= WAYPOINTS.length;
    const dTarget = last ? 0 : WAYPOINTS[idx];
    const wp = V.add(this.port, V.mul(this.axis, dTarget));
    const distLeg = V.len(V.sub(wp, g.r));
    const T = this.legTime(distLeg, (g.d + dTarget) / 2, last);
    const sol = this.solveTransfer(wp, T);
    if (!sol) { a.on = false; this.notify('Автопилот: перелёт не рассчитывается', 'bad'); return; }
    const res = this.applyBurn(V.sub(sol.v, g.v), 'auto');
    if (!res) { a.on = false; return; }
    this.usedAuto = true;
    a.leg = { idx, wp, t0: this.t, T: sol.T, fr: last ? [0.45, 0.8] : [0.5], ci: 0, dTarget };
  }

  autoUpdate() {
    const a = this.auto;
    if (this.fuel <= 1e-9) { a.on = false; a.leg = null; this.notify('Автопилот отключён: нет топлива', 'bad'); return; }
    if (!a.leg) { this.autoStartLeg(this.chooseWp()); return; }
    const leg = a.leg;
    const end = leg.t0 + leg.T;
    while (leg.ci < leg.fr.length && this.t >= leg.t0 + leg.fr[leg.ci] * leg.T - 1e-6) {
      const trem = end - this.t;
      if (trem > 8) {
        const sol = this.solveTransfer(leg.wp, trem);
        if (sol) {
          const dv = V.sub(sol.v, this.geom().v);
          if (V.len(dv) > 5e-4) this.applyBurn(dv, 'corr');
        }
      }
      leg.ci++;
    }
    if (this.t >= end - 1e-6) {
      const next = leg.idx < WAYPOINTS.length ? leg.idx + 1 : this.chooseWp();
      a.leg = null;
      this.autoStartLeg(next);
    }
  }

  autoNextTime() {
    const leg = this.auto.leg;
    if (!leg) return this.t;
    let te = leg.t0 + leg.T;
    if (leg.ci < leg.fr.length) te = Math.min(te, leg.t0 + leg.fr[leg.ci] * leg.T);
    return te;
  }

  /* ---- Очередь запланированных манёвров ---- */
  schedule(ev) {
    this.queue.push(ev);
    this.queue.sort((p, q) => p.t - q.t);
  }

  execEvent(ev) {
    const g = this.geom();
    if (ev.type === 'burn') this.applyBurn(ev.dv, 'queue');
    else if (ev.type === 'brake') this.applyBurn(V.mul(g.v, -1), 'brake');
    else if (ev.type === 'retarget') {
      const trem = ev.tEnd - this.t;
      if (trem > 5) {
        const sol = this.solveTransfer(ev.wp, trem);
        if (sol) this.applyBurn(V.sub(sol.v, g.v), 'corr');
      }
    }
  }

  processEvents() {
    let guard = 0;
    while (this.queue.length && this.queue[0].t <= this.t + 1e-6 && guard++ < 50) {
      this.execEvent(this.queue.shift());
    }
    if (this.auto.on && this.status === 'running') this.autoUpdate();
  }

  nextEventTime() {
    let te = Infinity;
    if (this.queue.length) te = this.queue[0].t;
    if (this.auto.on) te = Math.min(te, this.autoNextTime());
    return te;
  }

  /* Максимальный шаг: чтобы не «перепрыгнуть» зону захвата, корпус и мусор */
  maxStep() {
    const g = this.geom();
    const sp = Math.max(g.speed, 0.02);
    let h = clamp(0.25 * Math.max(g.d - this.cfg.rCap, 0.4) / sp, 0.02, 30);
    h = Math.min(h, clamp(0.25 * Math.max(g.rc - HULL_R, 0.4) / sp, 0.02, 30));
    for (const db of this.debris) {
      const dd = Math.hypot(db.st[0] - this.st[0], db.st[1] - this.st[1], db.st[2] - this.st[2]);
      const dv = Math.hypot(db.st[3] - this.st[3], db.st[4] - this.st[4], db.st[5] - this.st[5]);
      h = Math.min(h, clamp(0.25 * Math.max(dd - HAZARD_R, 0.5) / Math.max(dv, 0.05), 0.05, 30));
    }
    return Math.max(Math.min(h, this.cfg.limit - this.t), 1e-3);
  }

  stepBy(h) {
    this.st = cwPropagate(this.st, this.n, h);
    for (const db of this.debris) db.st = cwPropagate(db.st, this.n, h);
    this.t += h;
    if (this.t - this.lastTrail >= TRAIL_DT) {
      this.trail.push([this.t, this.st[0], this.st[1], this.st[2]]);
      this.lastTrail = this.t;
      if (this.trail.length > 4000) this.trail.splice(0, 200);
    }
    this.checkEnd();
  }

  advance(dt) {
    let rem = dt, guard = 0;
    while (rem > 1e-9 && this.status === 'running' && guard++ < 4000) {
      this.processEvents();
      if (this.status !== 'running') break;
      let h = Math.min(rem, this.maxStep());
      const te = this.nextEventTime();
      if (te - this.t < h) h = Math.max(te - this.t, 1e-6);
      this.stepBy(h);
      rem -= h;
    }
  }

  /* ---- Условия завершения ---- */
  checkEnd() {
    if (this.status !== 'running') return;
    const g = this.geom();
    if (g.d <= this.cfg.rCap) { this.finishCapture(g); return; }
    if (g.rc <= HULL_R) {
      this.finish('hull', 'СТОЛКНОВЕНИЕ С КОРПУСОМ', 'Аппарат врезался в корпус цели мимо порта стыковки.', [
        { ok: false, label: 'Заход в зону порта, а не в корпус', value: 'расстояние до центра ' + g.rc.toFixed(1) + ' м' }], false);
      return;
    }
    for (const db of this.debris) {
      const dd = Math.hypot(db.st[0] - this.st[0], db.st[1] - this.st[1], db.st[2] - this.st[2]);
      if (dd <= HAZARD_R) {
        this.finish('debris', 'СТОЛКНОВЕНИЕ С МУСОРОМ', 'Аппарат вошёл в опасную зону обломка (' + HAZARD_R + ' м).', [
          { ok: false, label: 'Расстояние до мусора > ' + HAZARD_R + ' м', value: dd.toFixed(1) + ' м' }], false);
        return;
      }
    }
    if (g.rc > this.lostDist) {
      this.finish('lost', 'ЦЕЛЬ ПОТЕРЯНА', 'Аппарат ушёл слишком далеко: ' + fmtDist(g.rc) + ' от цели.', [
        { ok: false, label: 'Дальность < ' + fmtDist(this.lostDist), value: fmtDist(g.rc) }], false);
      return;
    }
    if (this.t >= this.cfg.limit - 1e-6) {
      this.finish('timeout', 'ВРЕМЯ МИССИИ ИСТЕКЛО', 'Лимит времени ' + fmtTime(this.cfg.limit) + ' исчерпан до стыковки.', [
        { ok: false, label: 'Стыковка до конца лимита времени', value: fmtTime(this.t) }], false);
    }
  }

  finishCapture(g) {
    const c = this.cfg;
    const okS = g.speed <= c.vMax, okA = g.angle <= c.angMax;
    const checks = [
      { ok: true, label: 'Заход в зону захвата порта (≤ ' + c.rCap + ' м)', value: g.d.toFixed(2) + ' м' },
      { ok: okS, label: 'Скорость относительно цели ≤ ' + c.vMax + ' м/с', value: g.speed.toFixed(3) + ' м/с' },
      { ok: okA, label: 'Отклонение от оси порта ≤ ' + c.angMax + '°', value: g.angle.toFixed(1) + '°' },
      { ok: true, label: 'Запас Δv не превышен', value: this.fuelUsed.toFixed(2) + ' из ' + c.fuel.toFixed(1) + ' м/с' },
      { ok: true, label: 'Столкновений с корпусом и мусором не было', value: 'да' }
    ];
    if (okS && okA) {
      this.finish('docked', 'СТЫКОВКА ВЫПОЛНЕНА', 'Аппарат вошёл в зону захвата на допустимой скорости и в пределах угла коридора.', checks, true);
    } else if (!okS && !okA) {
      this.finish('crash', 'ЖЁСТКОЕ СТОЛКНОВЕНИЕ', 'Слишком высокая скорость и большой угол к оси порта.', checks, false);
    } else if (!okS) {
      this.finish('fast', 'СЛИШКОМ БЫСТРО', 'Контакт с портом на скорости выше допустимой: стыковочный механизм не сработал.', checks, false);
    } else {
      this.finish('angle', 'НЕСООСНЫЙ КОНТАКТ', 'Аппарат подошёл вне коридора: угол к оси порта больше допустимого.', checks, false);
    }
  }

  finish(kind, title, reason, checks, success) {
    if (this.status === 'done') return;
    const g = this.geom();
    this.status = 'done';
    this.auto.on = false;
    this.auto.leg = null;
    this.result = {
      kind, success: !!success, title, reason, checks,
      time: this.t, fuelUsed: this.fuelUsed, fuelLeft: this.fuel,
      burns: this.burns.length, usedAuto: this.usedAuto, g, score: null
    };
    if (success) this.result.score = this.computeScore(g);
    this.events.push({ type: 'end' });
  }

  computeScore(g) {
    const c = this.cfg;
    const prec = 150 * clamp(1 - g.angle / c.angMax, 0, 1) + 150 * clamp(1 - g.speed / c.vMax, 0, 1);
    const fuelFrac = c.fuel > 0 ? clamp(this.fuel / c.fuel, 0, 1) : 0;
    const fuelPts = 400 * fuelFrac;
    const par = this.par || c.limit * 0.35;
    const timePts = this.t <= par ? 300 : 300 * clamp((c.limit - this.t) / Math.max(c.limit - par, 1), 0, 1);
    const raw = 1000 + prec + fuelPts + timePts;
    const assist = this.usedAuto ? 0.6 : 1;
    const diff = (c.mult || 1) * (1 + c.errPct * 0.08);
    const pct = raw * assist / 2000;
    return {
      base: 1000, prec: Math.round(prec), fuel: Math.round(fuelPts), time: Math.round(timePts),
      raw: Math.round(raw), assist, diff, total: Math.round(raw * assist * diff),
      rank: pct >= 0.78 ? 'S' : pct >= 0.64 ? 'A' : pct >= 0.52 ? 'B' : 'C',
      medals: {
        fuel: fuelFrac >= 0.35,
        time: this.t <= par,
        prec: g.angle <= 0.4 * c.angMax && g.speed <= 0.5 * c.vMax
      },
      par, fuelFrac
    };
  }

  /* Сближение с мусором при дрейфе без новых импульсов */
  conjunction(horizon) {
    if (!this.debris.length) return null;
    let best = { d: Infinity, t: 0 };
    const steps = Math.ceil(horizon / 10);
    for (let i = 0; i <= steps; i++) {
      const tt = i * 10;
      const c = cwPropagate(this.st, this.n, tt);
      for (const db of this.debris) {
        const q = cwPropagate(db.st, this.n, tt);
        const d = Math.hypot(q[0] - c[0], q[1] - c[1], q[2] - c[2]);
        if (d < best.d) best = { d, t: tt };
      }
    }
    return best;
  }
}

/* ---- «Сухой прогон» автопилота без ошибок: оценка Δv и времени, расчёт мусора ---- */
function dryRun(cfg) {
  const c = Object.assign({}, cfg, { errPct: 0, debris: [], fuel: 1e9, limit: Math.max(cfg.limit, 6 * 3600) });
  const s = new Sim(c);
  s.start();
  s.setAuto(true);
  let g = 0;
  while (s.status === 'running' && g++ < 20000) s.advance(60);
  return {
    ok: !!(s.result && s.result.success),
    dv: s.fuelUsed, time: s.t, path: s.trail,
    reason: s.result ? s.result.kind : 'none'
  };
}

function pathAt(path, t) {
  let best = path[0];
  for (const p of path) { if (Math.abs(p[0] - t) < Math.abs(best[0] - t)) best = p; }
  return [best[1], best[2], best[3]];
}

function buildDebris(cfg, est, sc) {
  if (!sc || !sc.debris || !est || !est.ok) return [];
  const n = Math.sqrt(MU / Math.pow(R_E + cfg.alt * 1000, 3));
  return sc.debris.map((d) => {
    const tt = d.frac * est.time;
    const p = pathAt(est.path, tt);
    const st = [p[0] + d.off[0], p[1] + d.off[1], p[2] + d.off[2], d.vel[0], d.vel[1], d.vel[2]];
    return cwPropagate(st, n, -tt);
  });
}

/* ============================ 4. 3D-ВИД (canvas 2D, собственная перспектива) ============================ */
let canvas, ctx, W = 0, H = 0, DPR = 1, CX = 0, CY = 0, FOC = 600, hudBottom = 90;
let eye = [0, 0, 0], fw = [0, 0, -1], rt = [1, 0, 0], upv = [0, 1, 0];
const NEAR = 0.2;
const cam = { yaw: 0.55, pitch: 0.38, zoom: 1, mode: 'auto', fx: 0, fy: 0, fz: 0, dist: 120, ready: false };
const R3 = (p) => [p[1], p[0], -p[2]];   // LVLH (R,V,N) -> экранная система (X вправо, Y вверх, Z)
const LIGHT = V.norm([0.45, 0.85, 0.35]);
let stars = [];
let flash = null;

function camSpace(p) {
  const dx = p[0] - eye[0], dy = p[1] - eye[1], dz = p[2] - eye[2];
  return [dx * rt[0] + dy * rt[1] + dz * rt[2], dx * upv[0] + dy * upv[1] + dz * upv[2], dx * fw[0] + dy * fw[1] + dz * fw[2]];
}
const scr = (c) => [CX + c[0] * FOC / c[2], CY - c[1] * FOC / c[2]];

function line3(a, b) {
  let ca = camSpace(a), cb = camSpace(b);
  if (ca[2] < NEAR && cb[2] < NEAR) return false;
  if (ca[2] < NEAR) { const t = (NEAR - ca[2]) / (cb[2] - ca[2]); ca = [ca[0] + (cb[0] - ca[0]) * t, ca[1] + (cb[1] - ca[1]) * t, NEAR]; }
  else if (cb[2] < NEAR) { const t = (NEAR - cb[2]) / (ca[2] - cb[2]); cb = [cb[0] + (ca[0] - cb[0]) * t, cb[1] + (ca[1] - cb[1]) * t, NEAR]; }
  const pa = scr(ca), pb = scr(cb);
  ctx.moveTo(pa[0], pa[1]); ctx.lineTo(pb[0], pb[1]);
  return true;
}

/* --- 3D-модели из многоугольников (координаты: X вдоль орбиты, Y вверх, Z вбок; порт смотрит в -X) --- */
function box(cx, cy, cz, sx, sy, sz, c) {
  const x0 = cx - sx / 2, x1 = cx + sx / 2, y0 = cy - sy / 2, y1 = cy + sy / 2, z0 = cz - sz / 2, z1 = cz + sz / 2;
  return [
    { p: [[x0, y0, z0], [x1, y0, z0], [x1, y1, z0], [x0, y1, z0]], c },
    { p: [[x0, y0, z1], [x1, y0, z1], [x1, y1, z1], [x0, y1, z1]], c },
    { p: [[x0, y0, z0], [x1, y0, z0], [x1, y0, z1], [x0, y0, z1]], c },
    { p: [[x0, y1, z0], [x1, y1, z0], [x1, y1, z1], [x0, y1, z1]], c },
    { p: [[x0, y0, z0], [x0, y1, z0], [x0, y1, z1], [x0, y0, z1]], c },
    { p: [[x1, y0, z0], [x1, y1, z0], [x1, y1, z1], [x1, y0, z1]], c }
  ];
}
function cylX(xa, xb, ra, rb, n, c, c2) {
  const f = [];
  for (let i = 0; i < n; i++) {
    const a0 = i / n * TAU, a1 = (i + 1) / n * TAU;
    f.push({ p: [[xa, ra * Math.cos(a0), ra * Math.sin(a0)], [xb, rb * Math.cos(a0), rb * Math.sin(a0)],
      [xb, rb * Math.cos(a1), rb * Math.sin(a1)], [xa, ra * Math.cos(a1), ra * Math.sin(a1)]], c: i % 2 ? c : (c2 || c) });
  }
  [[xa, ra], [xb, rb]].forEach((e) => {
    if (e[1] > 0) {
      const p = [];
      for (let i = 0; i < n; i++) p.push([e[0], e[1] * Math.cos(i / n * TAU), e[1] * Math.sin(i / n * TAU)]);
      f.push({ p, c });
    }
  });
  return f;
}
const MODEL_TARGET = [].concat(
  cylX(-6, 7, 2.2, 2.2, 14, [205, 210, 220], [186, 192, 204]),
  cylX(-8, -6, 1.2, 2.2, 14, [190, 195, 205], [170, 176, 188]),
  cylX(-8.4, -8, 1.35, 1.35, 14, [255, 150, 40], [255, 190, 90]),
  cylX(7, 9, 2.2, 1.0, 14, [175, 180, 192]),
  box(2, 0, 0, 1, 0.8, 30, [150, 155, 165]),
  box(-1.5, 0, 9.5, 6, 0.15, 9, [40, 90, 170]), box(-1.5, 0, -9.5, 6, 0.15, 9, [40, 90, 170]),
  box(5.5, 0, 9.5, 6, 0.15, 9, [40, 90, 170]), box(5.5, 0, -9.5, 6, 0.15, 9, [40, 90, 170]),
  box(2, 3.2, 0, 3, 0.2, 7, [235, 238, 245])
);
const MODEL_CHASER = [].concat(
  cylX(-2.2, 1.6, 1.15, 1.15, 12, [235, 235, 245], [210, 212, 224]),
  cylX(1.6, 2.8, 1.15, 0.45, 12, [230, 190, 90], [210, 170, 70]),
  cylX(2.8, 3.2, 0.45, 0.45, 10, [255, 150, 40]),
  box(-1, 0, 3.4, 1.8, 0.1, 4.8, [50, 105, 190]), box(-1, 0, -3.4, 1.8, 0.1, 4.8, [50, 105, 190]),
  box(-2.4, 0, 0, 0.6, 1.6, 1.6, [70, 72, 80])
);
const MODEL_DEBRIS = [].concat(box(0, 0, 0, 2.4, 1.0, 1.6, [120, 110, 110]), box(1.2, 0.3, 0.2, 1.0, 1.4, 0.6, [150, 100, 90]));

function addModel(out, model, pos, rot, scale) {
  const cr = Math.cos(rot), sr = Math.sin(rot);
  for (const f of model) {
    const w = f.p.map((q) => {
      const x = q[0] * scale, y = q[1] * scale, z = q[2] * scale;
      return [x * cr - y * sr + pos[0], x * sr + y * cr + pos[1], z + pos[2]];
    });
    const cs = w.map(camSpace);
    let ok = true, ds = 0;
    for (const c of cs) { if (c[2] < NEAR) { ok = false; break; } ds += c[2]; }
    if (!ok) continue;
    out.push({ cs, c: f.c, n: V.norm(V.cross(V.sub(w[1], w[0]), V.sub(w[2], w[0]))), d: ds / cs.length });
  }
}
function visScale(pos, size, minPx) {
  const d = camSpace(pos)[2];
  if (d < NEAR) return 1;
  return Math.max(1, minPx / (FOC * size / d));
}

function resize() {
  DPR = Math.min(window.devicePixelRatio || 1, 2);
  W = canvas.clientWidth; H = canvas.clientHeight;
  canvas.width = Math.round(W * DPR); canvas.height = Math.round(H * DPR);
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  FOC = Math.min(W, H) * 1.05;
  CX = W / 2; CY = H * 0.47;
  const hud = document.getElementById('hud');
  hudBottom = hud ? hud.offsetHeight + 6 : 90;
  document.documentElement.style.setProperty('--hud-h', hudBottom + 'px');
}

function computeBasis() {
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch), sy = Math.sin(cam.yaw), cyw = Math.cos(cam.yaw);
  const dir = [cp * sy, sp, cp * cyw];
  eye = [cam.fx + dir[0] * cam.dist, cam.fy + dir[1] * cam.dist, cam.fz + dir[2] * cam.dist];
  fw = [-dir[0], -dir[1], -dir[2]];
  rt = V.norm(V.cross(fw, [0, 1, 0]));
  upv = V.cross(rt, fw);
}

function updateCamera(dt) {
  const g = sim.geom(), cr = R3(g.r);
  let f, d;
  if (cam.mode === 'auto') { f = [cr[0] / 2, cr[1] / 2, cr[2] / 2]; d = Math.max(g.rc * 1.5, 34); }
  else if (cam.mode === 'target') { f = [0, 0, 0]; d = 70; }
  else { f = cr; d = 28; }
  d *= cam.zoom;
  if (!cam.ready) { cam.fx = f[0]; cam.fy = f[1]; cam.fz = f[2]; cam.dist = d; cam.ready = true; }
  else {
    const k = 1 - Math.exp(-dt * 4);
    cam.fx += (f[0] - cam.fx) * k; cam.fy += (f[1] - cam.fy) * k; cam.fz += (f[2] - cam.fz) * k;
    cam.dist = Math.exp(Math.log(cam.dist) + (Math.log(d) - Math.log(cam.dist)) * k);
  }
}

function drawBackground() {
  const gr = ctx.createLinearGradient(0, 0, 0, H);
  gr.addColorStop(0, '#02040a'); gr.addColorStop(0.7, '#060c1c'); gr.addColorStop(1, '#0b1f44');
  ctx.fillStyle = gr; ctx.fillRect(0, 0, W, H);
  ctx.fillStyle = 'rgba(255,255,255,0.7)';
  for (const s of stars) {
    const x = (((s[0] - cam.yaw * 0.08) % 1) + 1) % 1 * W;
    const y = (((s[1] + cam.pitch * 0.08) % 1) + 1) % 1 * H;
    ctx.globalAlpha = s[2];
    ctx.fillRect(x, y, s[3], s[3]);
  }
  ctx.globalAlpha = 1;
  const eg = ctx.createRadialGradient(W / 2, H * 1.15, 10, W / 2, H * 1.15, H * 0.55);
  eg.addColorStop(0, 'rgba(60,140,255,0.28)'); eg.addColorStop(1, 'rgba(60,140,255,0)');
  ctx.fillStyle = eg; ctx.fillRect(0, 0, W, H);
}

function niceStep(raw) {
  const pow = Math.pow(10, Math.floor(Math.log10(raw)));
  const m = raw / pow;
  return (m < 1.5 ? 1 : m < 3.5 ? 2 : m < 7.5 ? 5 : 10) * pow;
}

function drawGrid() {
  const sp = niceStep(cam.dist / 5);
  const gx = Math.round(cam.fx / sp) * sp, gz = Math.round(cam.fz / sp) * sp;
  const N = 12, half = sp * N;
  ctx.strokeStyle = 'rgba(80,160,255,0.16)'; ctx.lineWidth = 1;
  ctx.beginPath();
  for (let i = -N; i <= N; i++) {
    line3([gx + i * sp, 0, gz - half], [gx + i * sp, 0, gz + half]);
    line3([gx - half, 0, gz + i * sp], [gx + half, 0, gz + i * sp]);
  }
  ctx.stroke();
  // сам «пол» — плоскость R = 0: ось V ярче
  ctx.strokeStyle = 'rgba(248,113,113,0.35)';
  ctx.beginPath(); line3([gx - half, 0, 0], [gx + half, 0, 0]); ctx.stroke();
  ctx.fillStyle = 'rgba(160,190,230,0.75)'; ctx.font = '11px system-ui, sans-serif'; ctx.textAlign = 'left';
  ctx.fillText('клетка сетки: ' + fmtDist(sp), 12, H - 76);
  return sp;
}

function perpBasis() {
  const a = sim.axis;
  return Math.abs(a[0]) > 0.5 ? [[0, 1, 0], [0, 0, 1]] : [[1, 0, 0], [0, 0, 1]];
}

function drawFunnel(g) {
  const c = sim.cfg, P = sim.port, a = sim.axis, tn = Math.tan(c.angMax * Math.PI / 180);
  const [e1, e2] = perpBasis();
  const Ld = Math.max(40, Math.min(g.d * 1.25, 1200));
  const inside = g.along > 0 && g.angle <= c.angMax;
  ctx.strokeStyle = inside ? 'rgba(61,220,151,0.75)' : 'rgba(61,220,151,0.32)';
  ctx.lineWidth = 1;
  const pt = (dd, ph, rr) => R3(V.add(V.add(P, V.mul(a, dd)), V.add(V.mul(e1, Math.cos(ph) * rr), V.mul(e2, Math.sin(ph) * rr))));
  ctx.beginPath();
  for (let k = 0; k < 8; k++) { const ph = k / 8 * TAU; line3(R3(P), pt(Ld, ph, Ld * tn)); }
  const rings = WAYPOINTS.filter((w) => w <= Ld).concat([Ld]);
  for (const w of rings) {
    for (let k = 0; k < 40; k++) line3(pt(w, k / 40 * TAU, w * tn), pt(w, (k + 1) / 40 * TAU, w * tn));
  }
  ctx.stroke();
  ctx.setLineDash([4, 6]); ctx.strokeStyle = 'rgba(61,220,151,0.6)';
  ctx.beginPath(); line3(R3(P), R3(V.add(P, V.mul(a, Ld)))); ctx.stroke();
  ctx.setLineDash([]);
  ctx.fillStyle = 'rgba(61,220,151,0.85)'; ctx.font = '10px system-ui, sans-serif'; ctx.textAlign = 'center';
  for (const w of WAYPOINTS) {
    if (w > Ld) continue;
    const cs = camSpace(R3(V.add(P, V.mul(a, w))));
    if (cs[2] > NEAR) { const s = scr(cs); ctx.beginPath(); ctx.arc(s[0], s[1], 2.5, 0, TAU); ctx.fill(); ctx.fillText(fmtDist(w), s[0], s[1] - 6); }
  }
}

function drawPaths(g) {
  // след
  const tr = sim.trail;
  if (tr.length > 1) {
    const start = Math.max(0, tr.length - 2500);
    ctx.strokeStyle = 'rgba(120,220,255,0.55)'; ctx.lineWidth = 1.6;
    ctx.beginPath();
    for (let i = start + 1; i < tr.length; i++) line3(R3([tr[i - 1][1], tr[i - 1][2], tr[i - 1][3]]), R3([tr[i][1], tr[i][2], tr[i][3]]));
    line3(R3([tr[tr.length - 1][1], tr[tr.length - 1][2], tr[tr.length - 1][3]]), R3(g.r));
    ctx.stroke();
  }
  // прогноз без новых импульсов
  const H1 = clamp(2 * g.d / Math.max(g.speed, 0.02), 120, sim.period * 0.95);
  ctx.setLineDash([6, 5]); ctx.strokeStyle = 'rgba(255,190,80,0.85)'; ctx.lineWidth = 1.4;
  ctx.beginPath();
  let prev = R3(g.r);
  for (let i = 1; i <= 90; i++) {
    const s = cwPropagate(sim.st, sim.n, H1 * i / 90);
    const p = R3(s);
    line3(prev, p); prev = p;
  }
  ctx.stroke();
  // предпросмотр запланированного перелёта
  if (planPreview) {
    const sol = sim.solveTransfer(planPreview.wp, planPreview.T);
    if (sol) {
      ctx.strokeStyle = 'rgba(77,208,255,0.95)'; ctx.lineWidth = 2;
      ctx.beginPath();
      const s0 = sim.st.slice(); s0[3] = sol.v[0]; s0[4] = sol.v[1]; s0[5] = sol.v[2];
      prev = R3(g.r);
      for (let i = 1; i <= 80; i++) {
        const p = R3(cwPropagate(s0, sim.n, sol.T * i / 80));
        line3(prev, p); prev = p;
      }
      ctx.stroke();
      const cs = camSpace(R3(planPreview.wp));
      if (cs[2] > NEAR) { const s = scr(cs); ctx.beginPath(); ctx.arc(s[0], s[1], 6, 0, TAU); ctx.stroke(); }
    }
  }
  ctx.setLineDash([]);
}

function drawScene(g) {
  const faces = [];
  const portRot = sim.cfg.axisKey === 'R' ? Math.PI / 2 : 0;
  const tPos = [0, 0, 0], cPos = R3(g.r);
  addModel(faces, MODEL_TARGET, tPos, portRot, visScale(tPos, 30, 34));
  addModel(faces, MODEL_CHASER, cPos, portRot, visScale(cPos, 7, 24));
  const tnow = performance.now() / 1000;
  const dInfo = [];
  for (const db of sim.debris) {
    const p = R3(db.st);
    addModel(faces, MODEL_DEBRIS, p, tnow * 0.6, visScale(p, 3, 14));
    dInfo.push(p);
  }
  // вертикальные «отвесы» к плоскости R = 0 — для ощущения глубины
  ctx.strokeStyle = 'rgba(120,220,255,0.3)'; ctx.lineWidth = 1; ctx.setLineDash([2, 4]);
  ctx.beginPath(); line3(cPos, [cPos[0], 0, cPos[2]]); ctx.stroke(); ctx.setLineDash([]);
  faces.sort((a, b) => b.d - a.d);
  ctx.lineWidth = 0.6; ctx.strokeStyle = 'rgba(0,0,0,0.35)';
  for (const f of faces) {
    const k = 0.32 + 0.68 * Math.abs(V.dot(f.n, LIGHT));
    ctx.fillStyle = 'rgb(' + (f.c[0] * k | 0) + ',' + (f.c[1] * k | 0) + ',' + (f.c[2] * k | 0) + ')';
    ctx.beginPath();
    for (let i = 0; i < f.cs.length; i++) { const p = scr(f.cs[i]); if (i) ctx.lineTo(p[0], p[1]); else ctx.moveTo(p[0], p[1]); }
    ctx.closePath(); ctx.fill(); ctx.stroke();
  }
  // зоны опасности мусора
  for (const p of dInfo) {
    const cs = camSpace(p);
    if (cs[2] > NEAR) {
      const s = scr(cs), r = FOC * HAZARD_R / cs[2];
      ctx.strokeStyle = 'rgba(255,93,108,0.7)'; ctx.setLineDash([5, 5]); ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.arc(s[0], s[1], Math.max(r, 6), 0, TAU); ctx.stroke(); ctx.setLineDash([]);
      ctx.fillStyle = 'rgba(255,120,130,0.95)'; ctx.font = '10px system-ui, sans-serif'; ctx.textAlign = 'center';
      ctx.fillText('МУСОР', s[0], s[1] - Math.max(r, 6) - 4);
    }
  }
  // подписи и линия до порта
  const portP = R3(sim.port);
  ctx.strokeStyle = 'rgba(255,255,255,0.35)'; ctx.setLineDash([3, 5]); ctx.lineWidth = 1;
  ctx.beginPath(); line3(cPos, portP); ctx.stroke(); ctx.setLineDash([]);
  label(tPos, 'ЦЕЛЬ', '#ffd479', 22);
  label(cPos, 'АППАРАТ', '#7fe3ff', 16);
  const mid = [(cPos[0] + portP[0]) / 2, (cPos[1] + portP[1]) / 2, (cPos[2] + portP[2]) / 2];
  const cm = camSpace(mid);
  if (cm[2] > NEAR) {
    const s = scr(cm);
    ctx.fillStyle = 'rgba(255,255,255,0.9)'; ctx.font = '11px system-ui, sans-serif'; ctx.textAlign = 'center';
    ctx.fillText(fmtDist(g.d), s[0], s[1] + 14);
  }
}

function label(pos, text, color, offset) {
  const cs = camSpace(pos);
  ctx.font = 'bold 11px system-ui, sans-serif'; ctx.textAlign = 'center';
  if (cs[2] > NEAR) {
    const s = scr(cs);
    if (s[0] > 0 && s[0] < W && s[1] > 0 && s[1] < H) {
      ctx.fillStyle = color; ctx.fillText(text, s[0], s[1] - offset);
      return;
    }
  }
  // за кадром: стрелка у края экрана
  let dx = cs[0], dy = -cs[1];
  if (cs[2] < 0) { dx = -dx; dy = -dy; }
  const l = Math.hypot(dx, dy) || 1;
  const ex = clamp(CX + dx / l * W, 24, W - 24), ey = clamp(CY + dy / l * H, hudBottom + 10, H - 90);
  ctx.fillStyle = color; ctx.fillText(text + ' ➤', ex, ey);
}

function drawFlash(g) {
  if (!flash) return;
  const age = (performance.now() - flash.t0) / 700;
  if (age >= 1) { flash = null; return; }
  const c0 = camSpace(R3(g.r));
  if (c0[2] < NEAR) return;
  const s0 = scr(c0);
  const dirR = V.norm(R3(flash.dv));
  const c1 = camSpace([R3(g.r)[0] + dirR[0], R3(g.r)[1] + dirR[1], R3(g.r)[2] + dirR[2]]);
  let dx = 0, dy = 0;
  if (c1[2] > NEAR) { const s1 = scr(c1); dx = s1[0] - s0[0]; dy = s1[1] - s0[1]; const l = Math.hypot(dx, dy) || 1; dx /= l; dy /= l; }
  const a = 1 - age;
  const rg = ctx.createRadialGradient(s0[0], s0[1], 1, s0[0], s0[1], 34);
  rg.addColorStop(0, 'rgba(255,220,140,' + (0.8 * a) + ')'); rg.addColorStop(1, 'rgba(255,140,40,0)');
  ctx.fillStyle = rg; ctx.beginPath(); ctx.arc(s0[0], s0[1], 34, 0, TAU); ctx.fill();
  ctx.strokeStyle = 'rgba(255,200,110,' + a + ')'; ctx.lineWidth = 3; ctx.lineCap = 'round';
  ctx.beginPath(); ctx.moveTo(s0[0], s0[1]); ctx.lineTo(s0[0] - dx * 46 * a, s0[1] - dy * 46 * a); ctx.stroke();
  ctx.lineCap = 'butt';
}

function drawGizmo() {
  const gx = 46, gy = hudBottom + 44, L = 26;
  ctx.fillStyle = 'rgba(8,14,26,0.55)';
  ctx.beginPath(); ctx.arc(gx, gy, L + 14, 0, TAU); ctx.fill();
  const axes = [['R', [0, 1, 0], '#4ade80'], ['V', [1, 0, 0], '#f87171'], ['N', [0, 0, -1], '#60a5fa']];
  ctx.lineWidth = 2; ctx.font = 'bold 11px system-ui, sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  for (const ax of axes) {
    const sx = V.dot(ax[1], rt) * L, sy = -V.dot(ax[1], upv) * L;
    ctx.strokeStyle = ax[2]; ctx.beginPath(); ctx.moveTo(gx, gy); ctx.lineTo(gx + sx, gy + sy); ctx.stroke();
    ctx.fillStyle = ax[2]; ctx.fillText(ax[0], gx + sx * 1.3, gy + sy * 1.3);
  }
  const ex = -V.dot([0, 1, 0], rt) * L, ey = V.dot([0, 1, 0], upv) * L;
  ctx.fillStyle = '#5aa8ff'; ctx.beginPath(); ctx.arc(gx + ex, gy + ey, 4, 0, TAU); ctx.fill();
  ctx.textBaseline = 'alphabetic';
}

function render(dt) {
  if (!ctx) return;
  updateCamera(dt);
  computeBasis();
  const g = sim.geom();
  drawBackground();
  drawGrid();
  drawFunnel(g);
  drawPaths(g);
  drawScene(g);
  drawFlash(g);
  drawGizmo();
}

/* ============================ 5. ПРИЛОЖЕНИЕ: ИНТЕРФЕЙС ============================ */
let sim = null, est = null, paused = true, warpIdx = 1, stepDv = 0.1;
let openName = null, planPreview = null, conj = null, lastSlow = 0, lastConj = 0, lastTs = 0;
const $ = (id) => document.getElementById(id);

function readCfg() {
  const sc = SCENARIOS.find((s) => s.id === $('selScenario').value) || SCENARIOS[0];
  const num = (id, def) => {
    const el = $(id), v = parseFloat(el.value);
    if (!Number.isFinite(v)) return def;
    const mn = el.min !== '' ? parseFloat(el.min) : -Infinity, mx = el.max !== '' ? parseFloat(el.max) : Infinity;
    return clamp(v, mn, mx);
  };
  return {
    id: sc.id, axisKey: sc.axis, mult: sc.mult,
    alt: num('inAlt', sc.alt), x0: num('inX0', sc.x), y0: num('inY0', sc.y), z0: num('inZ0', sc.z),
    drift: $('selDrift').value, fuel: num('inFuel', 5), errPct: num('inErr', sc.err),
    rCap: num('inRcap', 3), vMax: num('inVmax', 0.2), angMax: num('inAng', 20),
    limit: num('inLimit', 120) * 60, seed: Math.round(num('inSeed', 1)), debris: []
  };
}

function scenarioOf(id) { return SCENARIOS.find((s) => s.id === id) || SCENARIOS[0]; }

function fillFields(sc) {
  $('inAlt').value = sc.alt; $('inX0').value = sc.x; $('inY0').value = sc.y; $('inZ0').value = sc.z;
  $('selDrift').value = sc.drift; $('inErr').value = sc.err;
  $('inRcap').value = 3; $('inVmax').value = 0.2; $('inAng').value = 20;
  $('scDesc').textContent = sc.desc;
}

function refreshEstimate(fillBudget) {
  const cfg = readCfg();
  est = dryRun(cfg);
  const box = $('estimate');
  if (est.ok) {
    if (fillBudget) {
      $('inFuel').value = Math.max(1, Math.ceil(est.dv * scenarioOf(cfg.id).fuelK * 10) / 10);
      $('inLimit').value = clamp(Math.ceil(est.time * 2.5 / 600) * 10, 30, 600);
    }
    box.innerHTML = 'Оценка опорного плана (автопилот, без ошибок двигателей): <b>Δv ≈ ' + est.dv.toFixed(2) +
      ' м/с</b>, время <b>≈ ' + fmtTime(est.time) + '</b>. Эталонное время для медали — ' + fmtTime(est.time * 1.2) + '.';
  } else {
    box.textContent = 'Опорный план для этих параметров не построен (' + est.reason + '). Бюджет Δv и лимит времени задайте вручную.';
  }
}

function startNew() {
  const cfg = readCfg();
  est = dryRun(cfg);
  cfg.debris = buildDebris(cfg, est, scenarioOf(cfg.id));
  sim = new Sim(cfg);
  sim.par = est.ok ? est.time * 1.2 : cfg.limit * 0.35;
  paused = true; cam.ready = false; flash = null; planPreview = null; conj = null;
  closeSheet();
  $('startOverlay').hidden = false;
  $('stTitle').textContent = scenarioOf(cfg.id).title;
  $('stDesc').textContent = 'Цель: коснуться порта (оранжевое кольцо) на скорости ≤ ' + cfg.vMax + ' м/с и в пределах ' + cfg.angMax +
    '° от оси. Запас Δv: ' + cfg.fuel.toFixed(1) + ' м/с.';
  updateHud(true); updatePlayButton();
}

function startMission() {
  if (sim.status === 'done') { startNew(); return; }
  if (sim.status === 'ready') { sim.start(); }
  paused = false;
  $('startOverlay').hidden = true;
  updatePlayButton();
}

function togglePlay() {
  if (sim.status === 'ready') { startMission(); return; }
  if (sim.status === 'done') { startNew(); return; }
  paused = !paused;
  updatePlayButton();
}

function updatePlayButton() {
  const run = sim.status === 'running' && !paused;
  $('playIcon').textContent = run ? '⏸' : '▶';
  $('playLabel').textContent = sim.status === 'done' ? 'Заново' : run ? 'Пауза' : sim.status === 'ready' ? 'Пуск' : 'Дальше';
}

function effectiveWarp() {
  const g = sim.geom();
  let lim = g.d < 20 ? 3 : g.d < 60 ? 10 : g.d < 200 ? 40 : g.d < 800 ? 200 : 1000;
  if (sim.debris.length) {
    let dm = Infinity;
    for (const db of sim.debris) dm = Math.min(dm, Math.hypot(db.st[0] - sim.st[0], db.st[1] - sim.st[1], db.st[2] - sim.st[2]));
    if (dm < 150) lim = Math.min(lim, 5); else if (dm < 500) lim = Math.min(lim, 20);
  }
  return Math.max(1, Math.min(WARPS[warpIdx], lim));
}

function toast(text, kind) {
  const box = $('toast');
  const el = document.createElement('div');
  el.className = 'toast ' + (kind || '');
  el.textContent = text;
  box.appendChild(el);
  while (box.children.length > 3) box.removeChild(box.firstChild);
  setTimeout(() => { if (el.parentNode) el.parentNode.removeChild(el); }, 2800);
}

const KIND_NAMES = { manual: 'Импульс', auto: 'Автопилот: переход', corr: 'Коррекция', brake: 'Торможение', queue: 'Импульс по плану', plan: 'Перелёт' };

function handleEvents() {
  const evs = sim.events.splice(0, sim.events.length);
  for (const ev of evs) {
    if (ev.type === 'burn') {
      flash = { t0: performance.now(), dv: ev.rec.act };
      if (ev.rec.kind !== 'corr' || ev.rec.mag > 0.003) toast((KIND_NAMES[ev.rec.kind] || 'Импульс') + ': ' + ev.rec.mag.toFixed(3) + ' м/с', ev.rec.kind === 'auto' || ev.rec.kind === 'corr' ? 'info' : '');
    } else if (ev.type === 'msg') toast(ev.text, ev.kind);
    else if (ev.type === 'end') { showResult(); updatePlayButton(); }
  }
}

function manualBurn(dir) {
  if (sim.status !== 'running') { toast(sim.status === 'ready' ? 'Сначала нажмите «Начать миссию»' : 'Миссия завершена: нажмите «Заново»', 'warn'); return; }
  const vec = { 'R+': [1, 0, 0], 'R-': [-1, 0, 0], 'V+': [0, 1, 0], 'V-': [0, -1, 0], 'N+': [0, 0, 1], 'N-': [0, 0, -1] }[dir];
  sim.applyBurn(V.mul(vec, stepDv), 'manual');
}

function stopBurn() {
  if (sim.status !== 'running') return;
  sim.applyBurn(V.mul(sim.geom().v, -1), 'brake');
}

/* ---- Окна ---- */
function openSheet(name) {
  closeSheet();
  const el = $('sheet-' + name);
  if (!el) return;
  el.hidden = false; openName = name;
  $('backdrop').hidden = el.classList.contains('passive');
  $('backdrop').classList.toggle('dim-center', el.classList.contains('center'));
  document.querySelectorAll('.dock-btn[data-sheet]').forEach((b) => b.classList.toggle('active', b.dataset.sheet === name));
  if (name === 'plan') updatePlan();
  updateHud(true);
}
function closeSheet() {
  if (!openName) return;
  $('sheet-' + openName).hidden = true;
  $('backdrop').hidden = true;
  openName = null; planPreview = null;
  document.querySelectorAll('.dock-btn[data-sheet]').forEach((b) => b.classList.remove('active'));
}

/* ---- План: расчёт перелёта ---- */
function planInputs() {
  const dv = parseFloat($('inPlanD').value);
  const d = clamp(Number.isFinite(dv) ? dv : 300, 0, 5000);
  const T = clamp((parseFloat($('inPlanT').value) || 15) * 60, 60, sim.period * 0.4);
  return { d, T, wp: V.add(sim.port, V.mul(sim.axis, d)) };
}

function updatePlan() {
  const pi = planInputs();
  planPreview = { wp: pi.wp, T: pi.T };
  const sol = sim.solveTransfer(pi.wp, pi.T);
  const out = $('planOut');
  if (!sol) { out.textContent = 'Перелёт за это время не рассчитывается: измените время (избегайте ≈ половины периода орбиты).'; return; }
  const g = sim.geom();
  const dv1 = V.sub(sol.v, g.v);
  const s1 = sim.st.slice(); s1[3] = sol.v[0]; s1[4] = sol.v[1]; s1[5] = sol.v[2];
  const arr = cwPropagate(s1, sim.n, sol.T);
  const dv2 = V.len([arr[3], arr[4], arr[5]]);
  const brake = $('chkBrake').checked;
  const total = V.len(dv1) + (brake ? dv2 : 0);
  const ok = total <= sim.fuel;
  out.innerHTML = 'Δv₁ (старт): <b>' + V.len(dv1).toFixed(3) + ' м/с</b> <small>R ' + dv1[0].toFixed(3) + ' · V ' + dv1[1].toFixed(3) + ' · N ' + dv1[2].toFixed(3) + '</small><br>' +
    'Скорость прибытия: <b>' + dv2.toFixed(3) + ' м/с</b>' + (brake ? ' (будет погашена Δv₂)' : '') + '<br>' +
    'Итого: <b>' + total.toFixed(3) + ' м/с</b> — ' + (ok ? '<span class="okc">хватает</span>' : '<span class="badc">не хватает</span>') +
    ' (осталось ' + sim.fuel.toFixed(2) + ')<br>' + (sol.T !== pi.T ? '<small>Время скорректировано до ' + fmtTime(sol.T) + '</small>' : '');
}

function execPlan() {
  if (sim.status !== 'running') { toast('Сначала запустите миссию', 'warn'); return; }
  const pi = planInputs();
  const sol = sim.solveTransfer(pi.wp, pi.T);
  if (!sol) { toast('Перелёт не рассчитывается', 'bad'); return; }
  const res = sim.applyBurn(V.sub(sol.v, sim.geom().v), 'plan');
  if (!res) return;
  const t0 = sim.t;
  if ($('chkMid').checked) sim.schedule({ t: t0 + sol.T * 0.5, type: 'retarget', wp: pi.wp, tEnd: t0 + sol.T });
  if ($('chkBrake').checked) sim.schedule({ t: t0 + sol.T, type: 'brake' });
  toast('Перелёт запущен: прибытие через ' + fmtTime(sol.T), 'info');
  updatePlan();
}

/* ---- Обновление HUD и окон ---- */
function updateHud(force) {
  const g = sim.geom();
  $('hDist').textContent = fmtDist(g.d);
  $('hSpeed').textContent = fmtSpeed(g.speed);
  $('hFuel').textContent = sim.fuel.toFixed(2) + ' м/с';
  $('hTime').textContent = 'T+' + fmtTime(sim.t);
  $('hCoords').innerHTML = '<span class="cr">R ' + fmtCoord(g.r[0]) + '</span><span class="cv">V ' + fmtCoord(g.r[1]) + '</span><span class="cn">N ' + fmtCoord(g.r[2]) + '</span>';
  const near = g.d < 100;
  $('hSpeed').parentNode.className = 'cell' + (near ? (g.speed <= sim.cfg.vMax ? ' ok' : g.speed <= sim.cfg.vMax * 3 ? ' warn' : ' bad') : '');
  $('hFuel').parentNode.className = 'cell' + (sim.fuel < sim.cfg.fuel * 0.15 ? ' bad' : sim.fuel < sim.cfg.fuel * 0.35 ? ' warn' : '');
  $('chPhase').textContent = g.d > 1000 ? 'Дальнее наведение' : g.d > 100 ? 'Сближение' : g.d > 30 ? 'Ближний участок' : 'Финальный подход';
  const inCor = g.along > 0 && g.angle <= sim.cfg.angMax;
  $('chCorr').textContent = (inCor ? 'В коридоре ' : 'Вне коридора ') + (g.angle < 180 ? g.angle.toFixed(0) + '°' : '');
  $('chCorr').className = 'chip ' + (inCor ? 'ok' : 'warn');
  const eff = effectiveWarp();
  $('chWarp').textContent = '×' + eff + (eff < WARPS[warpIdx] ? ' (огр.)' : '');
  $('chAuto').hidden = !sim.auto.on;
  $('burnFuel').textContent = 'Δv: ' + sim.fuel.toFixed(2) + ' м/с';
  const last = sim.burns[sim.burns.length - 1];
  $('burnInfo').textContent = last ? 'Последний импульс: ' + (KIND_NAMES[last.kind] || '') + ' ' + last.mag.toFixed(3) + ' м/с (T+' + fmtTime(last.t) + ')' :
    'Нажмите кнопку направления — импульс будет выдан сразу, с ошибкой двигателя ' + sim.cfg.errPct + ' %.';
  // предупреждение о мусоре
  const al = $('alert');
  if (conj && conj.d < 250) {
    const danger = conj.d < HAZARD_R * 1.6;
    al.hidden = false;
    al.className = 'alert ' + (danger ? 'bad' : 'warn');
    al.textContent = (danger ? '⚠ СТОЛКНОВЕНИЕ С МУСОРОМ: ' : '⚠ Мусор рядом: ') + 'сближение до ' + conj.d.toFixed(0) + ' м через ' + fmtTime(conj.t);
  } else al.hidden = true;
  if (openName === 'data' || force) updateData();
  if (openName === 'plan') { updatePlan(); updatePlanStatus(); }
}

function updatePlanStatus() {
  const a = sim.auto;
  $('btnAuto').textContent = 'Автопилот: ' + (a.on ? 'включён' : 'выключен');
  $('btnAuto').classList.toggle('on', a.on);
  let s = 'Автопилот выключен. Вы управляете вручную (очки ×1).';
  if (a.on && a.leg) s = 'Этап ' + (a.leg.idx + 1) + ' из ' + (WAYPOINTS.length + 1) + ': к точке ' + (a.leg.dTarget ? fmtDist(a.leg.dTarget) + ' от порта' : 'порта') +
    ', прибытие через ' + fmtTime(Math.max(0, a.leg.t0 + a.leg.T - sim.t)) + '. Очки ×0,6.';
  else if (a.on) s = 'Автопилот рассчитывает следующий этап…';
  $('autoStatus').textContent = s;
  const ul = $('queueList');
  ul.innerHTML = '';
  if (!sim.queue.length) ul.innerHTML = '<li class="muted">Очередь пуста</li>';
  for (const q of sim.queue) {
    const li = document.createElement('li');
    li.textContent = 'через ' + fmtTime(q.t - sim.t) + ' — ' + (q.type === 'brake' ? 'торможение до нуля скорости' : q.type === 'retarget' ? 'коррекция курса к точке' : 'импульс');
    ul.appendChild(li);
  }
}

function updateData() {
  const g = sim.geom(), o = sim.orbitInfo(), o0 = sim.orb0, c = sim.cfg;
  const set = (id, v) => { $(id).textContent = v; };
  set('dR', fmtCoord(g.r[0]) + ' м'); set('dV', fmtCoord(g.r[1]) + ' м'); set('dN', fmtCoord(g.r[2]) + ' м');
  set('dvR', fmtCoord(g.v[0]) + ' м/с'); set('dvV', fmtCoord(g.v[1]) + ' м/с'); set('dvN', fmtCoord(g.v[2]) + ' м/с');
  set('dRange', fmtDist(g.d)); set('dClose', fmtSpeed(g.closing)); set('dLat', fmtDist(g.lat)); set('dAng', g.angle.toFixed(1) + '°');
  const km = (v) => (v / 1000).toFixed(2) + ' км';
  set('oDa', o.da.toFixed(0) + ' м (было ' + o0.da.toFixed(0) + ')');
  set('oPer', km(o.perigee) + ' (было ' + km(o0.perigee) + ')');
  set('oApo', km(o.apogee) + ' (было ' + km(o0.apogee) + ')');
  set('oT', (o.period / 60).toFixed(2) + ' мин (цель ' + (sim.period / 60).toFixed(2) + ')');
  set('oDrift', fmtCoord(o.drift) + ' м за виток');
  set('oN', o.Az.toFixed(0) + ' м');
  const crit = [
    [g.d <= c.rCap, 'Дальность до порта ≤ ' + c.rCap + ' м', fmtDist(g.d)],
    [g.speed <= c.vMax, 'Скорость ≤ ' + c.vMax + ' м/с', fmtSpeed(g.speed)],
    [g.along > 0 && g.angle <= c.angMax, 'Угол к оси ≤ ' + c.angMax + '°', g.angle.toFixed(1) + '°'],
    [sim.fuel > 0, 'Запас Δv не исчерпан', sim.fuel.toFixed(2) + ' м/с'],
    [sim.t < c.limit, 'Время до лимита', fmtTime(Math.max(0, c.limit - sim.t))]
  ];
  $('critList').innerHTML = crit.map((q) => '<li class="' + (q[0] ? 'okc' : 'badc') + '"><span>' + (q[0] ? '✓' : '•') + ' ' + q[1] + '</span><b>' + q[2] + '</b></li>').join('');
  const log = sim.burns.slice(-8).reverse();
  $('burnLog').innerHTML = log.length ? log.map((b) => '<li><span>T+' + fmtTime(b.t) + ' · ' + (KIND_NAMES[b.kind] || '') + '</span><b>' + b.mag.toFixed(3) + ' м/с</b></li>').join('') : '<li class="muted">Импульсов ещё не было</li>';
}

/* ---- Итог миссии ---- */
function getBest() { try { return JSON.parse(localStorage.getItem('rvsim_best_v1') || '{}'); } catch (e) { return {}; } }
function setBest(o) { try { localStorage.setItem('rvsim_best_v1', JSON.stringify(o)); } catch (e) { /* нет доступа к хранилищу */ } }

function showResult() {
  const r = sim.result;
  const title = $('resTitle');
  title.textContent = r.title;
  title.className = r.success ? 'okc' : 'badc';
  $('resReason').textContent = r.reason;
  $('resChecks').innerHTML = r.checks.map((q) => '<li class="' + (q.ok ? 'okc' : 'badc') + '"><span>' + (q.ok ? '✓' : '✗') + ' ' + q.label + '</span><b>' + q.value + '</b></li>').join('');
  const sc = r.score;
  let html = '<div class="row stats"><div><small>Время</small><b>' + fmtTime(r.time) + '</b></div><div><small>Затрачено Δv</small><b>' + r.fuelUsed.toFixed(2) + ' м/с</b></div><div><small>Импульсов</small><b>' + r.burns + '</b></div></div>';
  if (sc) {
    const best = getBest();
    const prev = best[sim.cfg.id] || 0;
    const rec = sc.total > prev;
    if (rec) { best[sim.cfg.id] = sc.total; setBest(best); }
    html += '<div class="rank r' + sc.rank + '">' + sc.rank + '</div>' +
      '<ul class="list">' +
      '<li><span>Стыковка</span><b>+' + sc.base + '</b></li>' +
      '<li><span>Точность (угол и скорость)</span><b>+' + sc.prec + ' / 300</b></li>' +
      '<li><span>Остаток Δv (' + Math.round(sc.fuelFrac * 100) + ' %)</span><b>+' + sc.fuel + ' / 400</b></li>' +
      '<li><span>Время (эталон ' + fmtTime(sc.par) + ')</span><b>+' + sc.time + ' / 300</b></li>' +
      '<li><span>Автопилот</span><b>×' + sc.assist + '</b></li>' +
      '<li><span>Сложность сценария и ошибок двигателей</span><b>×' + sc.diff.toFixed(2) + '</b></li></ul>' +
      '<div class="total">Итого: ' + sc.total + (rec ? ' · новый рекорд!' : ' · рекорд ' + prev) + '</div>' +
      '<div class="medals"><span class="' + (sc.medals.fuel ? 'got' : '') + '">⛽ Экономия</span><span class="' + (sc.medals.time ? 'got' : '') + '">⏱ Скорость</span><span class="' + (sc.medals.prec ? 'got' : '') + '">🎯 Точность</span></div>';
  } else {
    html += '<p class="hint">Очки начисляются только за успешную стыковку. Измените параметры или стратегию и попробуйте снова.</p>';
  }
  $('resScore').innerHTML = html;
  openSheet('result');
}

/* ---- Инициализация ---- */
function initApp() {
  canvas = $('view'); ctx = canvas.getContext('2d');
  const rnd = mulberry32(7);
  for (let i = 0; i < 140; i++) stars.push([rnd(), rnd(), 0.25 + rnd() * 0.6, rnd() < 0.12 ? 2 : 1]);
  $('selScenario').innerHTML = SCENARIOS.map((s) => '<option value="' + s.id + '">' + s.title + '</option>').join('');
  $('inSeed').value = 12345;
  fillFields(SCENARIOS[0]);
  refreshEstimate(true);
  startNew();
  resize();
  window.addEventListener('resize', resize);
  window.addEventListener('orientationchange', () => setTimeout(resize, 200));

  // окна и кнопки
  document.querySelectorAll('.dock-btn[data-sheet]').forEach((b) => b.addEventListener('click', () => {
    if (openName === b.dataset.sheet) closeSheet(); else openSheet(b.dataset.sheet);
  }));
  document.querySelectorAll('[data-close]').forEach((b) => b.addEventListener('click', closeSheet));
  $('backdrop').addEventListener('click', closeSheet);
  $('btnPlay').addEventListener('click', togglePlay);
  $('btnStart').addEventListener('click', startMission);
  $('btnHelp').addEventListener('click', () => openSheet('help'));
  $('btnHelpOk').addEventListener('click', () => { closeSheet(); try { localStorage.setItem('rvsim_seen', '1'); } catch (e) { /* ignore */ } });
  $('chWarp').addEventListener('click', () => { warpIdx = (warpIdx + 1) % WARPS.length; });
  $('btnCam').addEventListener('click', cycleCam);
  $('btnZoomIn').addEventListener('click', () => { cam.zoom = clamp(cam.zoom * 0.75, 0.03, 30); });
  $('btnZoomOut').addEventListener('click', () => { cam.zoom = clamp(cam.zoom / 0.75, 0.03, 30); });

  // параметры
  $('selScenario').addEventListener('change', () => { fillFields(scenarioOf($('selScenario').value)); refreshEstimate(true); });
  ['inAlt', 'inX0', 'inY0', 'inZ0', 'selDrift', 'inErr', 'inRcap', 'inVmax', 'inAng'].forEach((id) => $(id).addEventListener('change', () => refreshEstimate(false)));
  $('btnDefaults').addEventListener('click', () => { fillFields(scenarioOf($('selScenario').value)); refreshEstimate(true); });
  $('btnSeed').addEventListener('click', () => { $('inSeed').value = Math.floor(Math.random() * 90000) + 1000; });
  $('btnApply').addEventListener('click', () => { startNew(); toast('Параметры применены. Нажмите «Начать миссию»', 'info'); });
  $('btnRetry').addEventListener('click', startNew);
  $('btnResSetup').addEventListener('click', () => openSheet('setup'));

  // двигатели
  document.querySelectorAll('[data-dir]').forEach((b) => b.addEventListener('pointerdown', (e) => { e.preventDefault(); manualBurn(b.dataset.dir); }));
  $('btnStop').addEventListener('pointerdown', (e) => { e.preventDefault(); stopBurn(); });
  document.querySelectorAll('[data-step]').forEach((b) => b.addEventListener('click', () => {
    stepDv = parseFloat(b.dataset.step);
    document.querySelectorAll('[data-step]').forEach((x) => x.classList.toggle('active', x === b));
  }));

  // план и автопилот
  $('btnAuto').addEventListener('click', () => {
    if (sim.status !== 'running') { toast('Сначала запустите миссию', 'warn'); return; }
    sim.setAuto(!sim.auto.on);
    updatePlanStatus();
  });
  $('btnPlanExec').addEventListener('click', execPlan);
  $('btnPlanClear').addEventListener('click', () => { planPreview = null; });
  $('btnQueueClear').addEventListener('click', () => { sim.queue.length = 0; updatePlanStatus(); });
  ['inPlanD', 'inPlanT', 'chkBrake'].forEach((id) => $(id).addEventListener('input', () => { if (openName === 'plan') updatePlan(); }));

  // жесты по 3D-виду
  const ptrs = new Map();
  let pinch0 = 0, zoom0 = 1;
  canvas.addEventListener('pointerdown', (e) => {
    canvas.setPointerCapture(e.pointerId);
    ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
    if (ptrs.size === 2) { const a = [...ptrs.values()]; pinch0 = Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y); zoom0 = cam.zoom; }
  });
  canvas.addEventListener('pointermove', (e) => {
    const p = ptrs.get(e.pointerId);
    if (!p) return;
    const dx = e.clientX - p.x, dy = e.clientY - p.y;
    p.x = e.clientX; p.y = e.clientY;
    if (ptrs.size === 1) { cam.yaw -= dx * 0.006; cam.pitch = clamp(cam.pitch + dy * 0.006, -1.45, 1.45); }
    else if (ptrs.size === 2) {
      const a = [...ptrs.values()], d = Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y);
      if (pinch0 > 0 && d > 0) cam.zoom = clamp(zoom0 * pinch0 / d, 0.03, 30);
    }
  });
  const up = (e) => { ptrs.delete(e.pointerId); };
  canvas.addEventListener('pointerup', up);
  canvas.addEventListener('pointercancel', up);
  canvas.addEventListener('wheel', (e) => { e.preventDefault(); cam.zoom = clamp(cam.zoom * Math.exp(e.deltaY * 0.001), 0.03, 30); }, { passive: false });

  // клавиатура (компьютер)
  window.addEventListener('keydown', (e) => {
    if (e.target && e.target.matches && e.target.matches('input,select,textarea')) return;
    const k = e.key.toLowerCase();
    const map = { w: 'R+', s: 'R-', a: 'V-', d: 'V+', q: 'N-', e: 'N+', arrowup: 'R+', arrowdown: 'R-', arrowleft: 'V-', arrowright: 'V+' };
    if (map[k]) { manualBurn(map[k]); e.preventDefault(); }
    else if (k === ' ') { togglePlay(); e.preventDefault(); }
    else if (k === 'x') stopBurn();
    else if (k === 'c') cycleCam();
    else if (k === 'escape') closeSheet();
    else if (k >= '1' && k <= '5') warpIdx = parseInt(k, 10) - 1;
  });

  let seen = false;
  try { seen = localStorage.getItem('rvsim_seen') === '1'; } catch (e) { /* ignore */ }
  if (!seen) openSheet('help');
  lastTs = performance.now();
  requestAnimationFrame(frame);
}

function cycleCam() {
  cam.mode = cam.mode === 'auto' ? 'target' : cam.mode === 'target' ? 'chaser' : 'auto';
  $('btnCam').querySelector('span').textContent = { auto: 'Авто', target: 'Цель', chaser: 'Аппарат' }[cam.mode];
}

function frame(now) {
  const dt = Math.min(0.1, (now - lastTs) / 1000);
  lastTs = now;
  if (sim.status === 'running' && !paused) sim.advance(dt * effectiveWarp());
  handleEvents();
  if (now - lastSlow > 120) { lastSlow = now; updateHud(false); }
  if (sim.debris.length && now - lastConj > 500) {
    lastConj = now;
    const hz = sim.auto.leg ? sim.auto.leg.t0 + sim.auto.leg.T - sim.t + 5 : Math.min(2400, sim.period * 0.5);
    conj = sim.status === 'running' ? sim.conjunction(clamp(hz, 30, 3000)) : null;
  }
  render(dt);
  requestAnimationFrame(frame);
}

if (typeof window !== 'undefined') window.addEventListener('DOMContentLoaded', initApp);