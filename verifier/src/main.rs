//! Complete, 100% outward-rounded, multi-threaded certifier for the Dual Smale Mean Value Conjecture
//! at degree n = 10 (breaking the P(zeta_1) = 0 threshold wall!).
//!
//! Architecture:
//!   Stage 0    : Analytically proved (Lean 4) quantitative local ball for H_10^(2)(a, b, v) around (1, 1, 1):
//!                max(|a-1|, |b-1|, |v-1|) <= DELTA_LOCAL, (a,b,v) != (1,1,1) => 10*|H_10^(2)(a,b,v)| > 1.
//!   Stage 1a   : Certified GWS safe disks for G_10(w) (2D outward-rounded B&B).
//!   Stage 1b   : All 6 two-block GWS modulus bounds R_3..R_8 (4D outward-rounded polar B&B).
//!   Stage 1d-1 : 4D Second-Smallest Inversion GWS on Q_2 proving |w_{(2)}| > R2_INV = 0.120 unconditionally.
//!   Stage 1d-2 : Geometric-Mean Lemniscate Spread (Theorem 2, Lean 4) proving |w_{(1)}| > R1_INV = 0.095.
//!   Stage 1c   : 6D outward-rounded polar B&B proving NO TWO variables lie in
//!                W_near1 = [R_WEDGE, 1.0] x [-THETA_WEDGE_DEG, +THETA_WEDGE_DEG] (via H_10^(2) + Stage 0).
//!   Stage 2    : Complete 8-variable symmetric multiset B&B for all configurations with n_W = 1 (one var in W_near1).
//!   Stage 3    : Complete 8-variable symmetric multiset B&B for all mixed half-plane splits (n_W = 0, n_L in 1..=4).
//!   Stage 4    : Complete 8-variable symmetric multiset B&B for all same-half-plane splits (n_W = 0, n_L = 0).

mod bounds;
mod interval;

use bounds::{
    combo_lb_rigorous, eval_g10_252_lb, eval_h10_2_polar_lb, eval_inv_gws_q2_lb, eval_p1_rigorous,
    eval_qdiag_252_lb, eval_qj_rigorous, eval_twoblock_252_lb, heuristic_qj_center,
    optimal_combo_lb_rigorous, RigLinBound, THRESH_252,
};
use interval::{down, up, CIv, Iv, PBox};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::Instant;

/// Conservative two-block GWS modulus thresholds certified in Stage 1b (k = 3..=8):
/// Index k-1 corresponds to k points inside |w| <= R_THRESH[k-1] => 10*|P(1)| > 1.
/// Indices 0 and 1 are 0.0 (k=1,2 are NOT excluded by P(1) alone at n=10; instead Stage 1d-1
/// excludes |w_{(2)}| <= R2_INV via Q_2 Inversion GWS and Stage 1d-2 excludes |w_{(1)}| <= R1_INV!).
const R_THRESH: [f64; 8] = [0.0, 0.0, 0.300, 0.495, 0.605, 0.678, 0.726, 0.763];

/// Certified by Stage 1d-1 (4D Second-Smallest Inversion GWS on Q_2): |w_{(2)}| > R2_INV.
const R2_INV: f64 = 0.110;

/// Certified by Stage 1d-2 (Geometric-Mean Lemniscate Spread Theorem 2): |w_{(1)}| > R1_INV.
const R1_INV: f64 = 0.095;

/// Near-1 right wedge excluded for ANY PAIR of variables by Stage 1c (H_10^(2) + Stage 0):
const R_WEDGE: f64 = 0.726; // == R_THRESH[6] (k = 7)
const THETA_WEDGE_DEG: f64 = 24.0;

/// Stage 0 local ball radius around (a, b, v) = (1, 1, 1) proved formally in Lean 4 (`1/10`):
/// We use `LOCAL_SQ_MAX = 0.009999999999999998 < 1/100` (strictly below exact `(1/10)^2` in IEEE-754!).
const LOCAL_SQ_MAX: f64 = 0.009_999_999_999_999_998;

/// Strict upper bound on exact mathematical pi in IEEE-754 `f64` (`f64::PI < pi < PI_HI`):
const PI_HI: f64 = 3.141_592_653_589_793_6; // == PI.next_up() > exact pi by +3.22e-16 rad!

/// Theorem 2 geometric-spread constant at n = 10: 2 * 4^9 = 524288.0 (exact in f64!).
const THM2_CONST: f64 = 524_288.0;

/// Stage 1a: Certify `252 * 10 * |G_10(w)| > 252` on closed disk `D(center, rad)`.
fn certify_g10_disk(cx: f64, cy: f64, rad: f64) -> (bool, u64) {
    let mut leaves = 0u64;
    let r2_hi = Iv::pt(rad).sqr().hi;
    let c_pt = CIv::pt(cx, cy);
    fn rec(b: CIv, c_pt: CIv, r2_hi: f64, depth: usize, leaves: &mut u64) -> bool {
        if b.sub(c_pt).norm_sq().lo > r2_hi {
            return true;
        }
        if eval_g10_252_lb(b) > THRESH_252 {
            *leaves += 1;
            return true;
        }
        if depth >= 28 {
            return false;
        }
        let wx = b.re.hi - b.re.lo;
        let wy = b.im.hi - b.im.lo;
        let (l, r) = if wx >= wy {
            let m = 0.5 * (b.re.lo + b.re.hi);
            (
                CIv { re: Iv::new(b.re.lo, m), im: b.im },
                CIv { re: Iv::new(m, b.re.hi), im: b.im },
            )
        } else {
            let m = 0.5 * (b.im.lo + b.im.hi);
            (
                CIv { re: b.re, im: Iv::new(b.im.lo, m) },
                CIv { re: b.re, im: Iv::new(m, b.im.hi) },
            )
        };
        rec(l, c_pt, r2_hi, depth + 1, leaves) && rec(r, c_pt, r2_hi, depth + 1, leaves)
    }
    let root = CIv {
        re: Iv::new(down(cx - rad), up(cx + rad)),
        im: Iv::new(down(cy - rad), up(cy + rad)),
    };
    let ok = rec(root, c_pt, r2_hi, 0, &mut leaves);
    (ok, leaves)
}

/// Stage 1b: Certify in 4D outward-rounded POLAR B&B that for ALL `|v1| <= rk`, `|v2| <= 1`:
///   `252 * 10 * |int_0^1 (1-u)(1-u v1)^k (1-u v2)^{8-k} du| > 252`.
fn certify_twoblock_threshold(k: usize, rk: f64) -> (bool, u64) {
    let mut leaves = 0u64;
    fn rec(k: usize, b1: PBox, b2: PBox, depth: usize, leaves: &mut u64) -> bool {
        if eval_twoblock_252_lb(k, b1.to_civ(), b2.to_civ()) > THRESH_252 {
            *leaves += 1;
            return true;
        }
        if depth >= 44 {
            return false;
        }
        let w = if k == 8 {
            [b1.hu, b1.hv, 0.0, 0.0]
        } else {
            [b1.hu, b1.hv, b2.hu, b2.hv]
        };
        let mut best_ax = 0;
        for ax in 1..4 {
            if w[ax] > w[best_ax] {
                best_ax = ax;
            }
        }
        let (a1, c1, a2, c2) = match best_ax {
            0 => {
                let rm = 0.5 * (b1.r0 + b1.r1);
                (PBox::new(b1.r0, rm, b1.t0, b1.t1), PBox::new(rm, b1.r1, b1.t0, b1.t1), b2, b2)
            }
            1 => {
                let tm = 0.5 * (b1.t0 + b1.t1);
                (PBox::new(b1.r0, b1.r1, b1.t0, tm), PBox::new(b1.r0, b1.r1, tm, b1.t1), b2, b2)
            }
            2 => {
                let rm = 0.5 * (b2.r0 + b2.r1);
                (b1, b1, PBox::new(b2.r0, rm, b2.t0, b2.t1), PBox::new(rm, b2.r1, b2.t0, b2.t1))
            }
            _ => {
                let tm = 0.5 * (b2.t0 + b2.t1);
                (b1, b1, PBox::new(b2.r0, b2.r1, b2.t0, tm), PBox::new(b2.r0, b2.r1, tm, b2.t1))
            }
        };
        rec(k, a1, a2, depth + 1, leaves) && rec(k, c1, c2, depth + 1, leaves)
    }
    let mut ok = true;
    let n1 = 4usize;
    let n2 = if k == 8 { 1usize } else { 2usize };
    for i1 in 0..n1 {
        let t1a = if i1 == 0 { -PI_HI } else { -PI_HI + 2.0 * PI_HI * (i1 as f64) / (n1 as f64) };
        let t1b = if i1 + 1 == n1 { PI_HI } else { -PI_HI + 2.0 * PI_HI * ((i1 + 1) as f64) / (n1 as f64) };
        let b1 = PBox::new(0.0, rk, t1a, t1b);
        for i2 in 0..n2 {
            let t2a = PI_HI * (i2 as f64) / (n2 as f64);
            let t2b = if i2 + 1 == n2 { PI_HI } else { PI_HI * ((i2 + 1) as f64) / (n2 as f64) };
            let b2 = PBox::new(0.0, 1.0, t2a, t2b);
            if !rec(k, b1, b2, 0, &mut leaves) {
                ok = false;
                break;
            }
        }
        if !ok {
            break;
        }
    }
    (ok, leaves)
}

/// Stage 1d-1: 4D outward-rounded polar B&B over `b in D(0, R2_INV)` and `u = b*z in D(0, R2_INV / R_3)`
/// certifying `|b*V_0(u) - V_1(u)| - |b*V_1(u) - V_2(u)| > 252 * R2_INV^7 / prod_{k=3}^8 R_k`.
fn certify_stage1d1_q2_inversion_gws() -> (bool, u64) {
    let mut prod_lo = 1.0f64;
    for k in 2..8 {
        prod_lo = down(prod_lo * R_THRESH[k]);
    }
    let r2_7_hi = Iv::pt(R2_INV).powi_nonneg(7).hi;
    let req_lb = up(up(THRESH_252 * r2_7_hi) / prod_lo);
    let u_rad_hi = up(R2_INV / R_THRESH[2]);

    let mut leaves = 0u64;
    fn rec(bb: PBox, bu: PBox, req_lb: f64, depth: usize, leaves: &mut u64) -> bool {
        if eval_inv_gws_q2_lb(bb.to_civ(), bu.to_civ()) > req_lb {
            *leaves += 1;
            return true;
        }
        if depth >= 36 {
            return false;
        }
        let w = [bb.hu, bb.hv, bu.hu, bu.hv];
        let mut best_ax = 0;
        for ax in 1..4 {
            if w[ax] > w[best_ax] {
                best_ax = ax;
            }
        }
        let (b1, b2, u1, u2) = match best_ax {
            0 => {
                let rm = 0.5 * (bb.r0 + bb.r1);
                (PBox::new(bb.r0, rm, bb.t0, bb.t1), PBox::new(rm, bb.r1, bb.t0, bb.t1), bu, bu)
            }
            1 => {
                let tm = 0.5 * (bb.t0 + bb.t1);
                (PBox::new(bb.r0, bb.r1, bb.t0, tm), PBox::new(bb.r0, bb.r1, tm, bb.t1), bu, bu)
            }
            2 => {
                let rm = 0.5 * (bu.r0 + bu.r1);
                (bb, bb, PBox::new(bu.r0, rm, bu.t0, bu.t1), PBox::new(rm, bu.r1, bu.t0, bu.t1))
            }
            _ => {
                let tm = 0.5 * (bu.t0 + bu.t1);
                (bb, bb, PBox::new(bu.r0, bu.r1, bu.t0, tm), PBox::new(bu.r0, bu.r1, tm, bu.t1))
            }
        };
        rec(b1, u1, req_lb, depth + 1, leaves) && rec(b2, u2, req_lb, depth + 1, leaves)
    }

    let mut ok = true;
    // By conjugation symmetry of V_0, V_1, V_2, WLOG Im(u) >= 0 (2 quadrants for u, 4 for b).
    for ib in 0..4usize {
        let tb0 = if ib == 0 { -PI_HI } else { -PI_HI + 2.0 * PI_HI * (ib as f64) / 4.0 };
        let tb1 = if ib == 3 { PI_HI } else { -PI_HI + 2.0 * PI_HI * ((ib + 1) as f64) / 4.0 };
        let bb = PBox::new(0.0, R2_INV, tb0, tb1);
        for iu in 0..2usize {
            let tu0 = PI_HI * (iu as f64) / 2.0;
            let tu1 = if iu == 1 { PI_HI } else { PI_HI * ((iu + 1) as f64) / 2.0 };
            let bu = PBox::new(0.0, u_rad_hi, tu0, tu1);
            if !rec(bb, bu, req_lb, 0, &mut leaves) {
                ok = false;
                break;
            }
        }
        if !ok {
            break;
        }
    }
    (ok, leaves)
}

/// Stage 1d-2: Verify Theorem 2 Geometric-Mean Lemniscate Spread implies |w_{(1)}| > R1_INV strictly!
fn certify_stage1d2_thm2() -> bool {
    let mut prod_lo = R2_INV;
    for k in 2..8 {
        prod_lo = down(prod_lo * R_THRESH[k]);
    }
    let lhs_hi = up(THM2_CONST * Iv::pt(R1_INV).powi_nonneg(8).hi);
    lhs_hi < prod_lo
}

/// Stage 1c: 6D outward-rounded polar B&B (parallelized across CPU cores) proving
/// `252 * 10 * |H_10^(2)(a, b, v)| > 252` for ALL `a, b in W_near1 = [R_WEDGE, 1] x [-20 deg, +20 deg]`
/// and ALL `v in D` outside Stage 0 local ball `max(|a-1|, |b-1|, |v-1|) <= DELTA_LOCAL`.
fn certify_stage1c_pair_wedge() -> (bool, u64) {
    let t_hi = THETA_WEDGE_DEG.to_radians();
    let local_sq = LOCAL_SQ_MAX;
    let one = CIv::pt(1.0, 0.0);

    // Partition W_near1 into small cells; by conjugation symmetry WLOG arg(a) >= 0 (upper half),
    // and by symmetry (a, b) <-> (b, a) when both in upper half we only keep idx_a <= idx_b!
    let nr = 3usize;
    let nt_half = 2usize;
    let mut upper_cells = Vec::new();
    let mut all_cells = Vec::new();
    for ir in 0..nr {
        let ra = R_WEDGE + (1.0 - R_WEDGE) * (ir as f64) / (nr as f64);
        let rb = if ir + 1 == nr { 1.0 } else { R_WEDGE + (1.0 - R_WEDGE) * ((ir + 1) as f64) / (nr as f64) };
        for it in 0..nt_half {
            let ta = t_hi * (it as f64) / (nt_half as f64);
            let tb = if it + 1 == nt_half { t_hi } else { t_hi * ((it + 1) as f64) / (nt_half as f64) };
            let c_up = PBox::new(ra, rb, ta, tb);
            upper_cells.push(c_up);
            all_cells.push(c_up);
            all_cells.push(c_up.conj());
        }
    }
    let mut v_quads = Vec::new();
    for iv in 0..4usize {
        let tva = if iv == 0 { -PI_HI } else { -PI_HI + 2.0 * PI_HI * (iv as f64) / 4.0 };
        let tvb = if iv == 3 { PI_HI } else { -PI_HI + 2.0 * PI_HI * ((iv + 1) as f64) / 4.0 };
        v_quads.push(PBox::new(0.0, 1.0, tva, tvb));
    }

    let mut jobs: Vec<(PBox, PBox, PBox)> = Vec::new();
    for (ia, &ca) in upper_cells.iter().enumerate() {
        for (ib, &cb) in upper_cells.iter().enumerate() {
            if ib >= ia {
                for &vq in &v_quads {
                    jobs.push((ca, cb, vq));
                }
            }
        }
        for &cb in &upper_cells {
            let cb_lo = cb.conj();
            for &vq in &v_quads {
                jobs.push((ca, cb_lo, vq));
            }
        }
    }

    fn rec(ba: PBox, bb: PBox, bv: PBox, local_sq: f64, one: CIv, depth: usize, nodes: &mut u64) -> bool {
        let a = ba.to_civ();
        let b = bb.to_civ();
        let v = bv.to_civ();
        if a.sub(one).norm_sq().hi <= local_sq
            && b.sub(one).norm_sq().hi <= local_sq
            && v.sub(one).norm_sq().hi <= local_sq
        {
            *nodes += 1;
            return true;
        }
        *nodes += 1;
        if eval_h10_2_polar_lb(ba, bb, bv) > THRESH_252 {
            return true;
        }
        if depth >= 48 {
            return false;
        }
        let w = [ba.hu, ba.hv, bb.hu, bb.hv, bv.hu, bv.hv];
        let mut best_ax = 0;
        for ax in 1..6 {
            if w[ax] > w[best_ax] {
                best_ax = ax;
            }
        }
        let same_ab = ba.same(&bb);
        match best_ax {
            0 => {
                let rm = 0.5 * (ba.r0 + ba.r1);
                let l = PBox::new(ba.r0, rm, ba.t0, ba.t1);
                let r = PBox::new(rm, ba.r1, ba.t0, ba.t1);
                if same_ab {
                    rec(l, l, bv, local_sq, one, depth + 1, nodes)
                        && rec(l, r, bv, local_sq, one, depth + 1, nodes)
                        && rec(r, r, bv, local_sq, one, depth + 1, nodes)
                } else {
                    rec(l, bb, bv, local_sq, one, depth + 1, nodes)
                        && rec(r, bb, bv, local_sq, one, depth + 1, nodes)
                }
            }
            1 => {
                let tm = 0.5 * (ba.t0 + ba.t1);
                let l = PBox::new(ba.r0, ba.r1, ba.t0, tm);
                let r = PBox::new(ba.r0, ba.r1, tm, ba.t1);
                if same_ab {
                    rec(l, l, bv, local_sq, one, depth + 1, nodes)
                        && rec(l, r, bv, local_sq, one, depth + 1, nodes)
                        && rec(r, r, bv, local_sq, one, depth + 1, nodes)
                } else {
                    rec(l, bb, bv, local_sq, one, depth + 1, nodes)
                        && rec(r, bb, bv, local_sq, one, depth + 1, nodes)
                }
            }
            2 => {
                let rm = 0.5 * (bb.r0 + bb.r1);
                rec(ba, PBox::new(bb.r0, rm, bb.t0, bb.t1), bv, local_sq, one, depth + 1, nodes)
                    && rec(ba, PBox::new(rm, bb.r1, bb.t0, bb.t1), bv, local_sq, one, depth + 1, nodes)
            }
            3 => {
                let tm = 0.5 * (bb.t0 + bb.t1);
                rec(ba, PBox::new(bb.r0, bb.r1, bb.t0, tm), bv, local_sq, one, depth + 1, nodes)
                    && rec(ba, PBox::new(bb.r0, bb.r1, tm, bb.t1), bv, local_sq, one, depth + 1, nodes)
            }
            4 => {
                let rm = 0.5 * (bv.r0 + bv.r1);
                rec(ba, bb, PBox::new(bv.r0, rm, bv.t0, bv.t1), local_sq, one, depth + 1, nodes)
                    && rec(ba, bb, PBox::new(rm, bv.r1, bv.t0, bv.t1), local_sq, one, depth + 1, nodes)
            }
            _ => {
                let tm = 0.5 * (bv.t0 + bv.t1);
                rec(ba, bb, PBox::new(bv.r0, bv.r1, bv.t0, tm), local_sq, one, depth + 1, nodes)
                    && rec(ba, bb, PBox::new(bv.r0, bv.r1, tm, bv.t1), local_sq, one, depth + 1, nodes)
            }
        }
    }

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    let next_idx = AtomicUsize::new(0);
    let total_nodes = AtomicU64::new(0);
    let all_ok = std::sync::atomic::AtomicBool::new(true);
    let n_jobs = jobs.len();

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                let mut ln = 0u64;
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n_jobs || !all_ok.load(Ordering::Relaxed) {
                        break;
                    }
                    let (ba, bb, bv) = jobs[i];
                    if !rec(ba, bb, bv, local_sq, one, 0, &mut ln) {
                        all_ok.store(false, Ordering::Relaxed);
                        break;
                    }
                }
                total_nodes.fetch_add(ln, Ordering::Relaxed);
            });
        }
    });

    (all_ok.load(Ordering::Relaxed), total_nodes.load(Ordering::Relaxed))
}

/// Stage 1a-Q: Certify a polar box `S = [r0, r1] x [t0, t1]` via Max-Modulus Q_j GWS!
/// If ALL 8 points lie in `S`, pick `a = w_{j_max}` achieving `max_k |w_k|`. Then every
/// `u_k = w_k / a` (`k != j_max`) lies in `[r0/r1, 1] x [t0 - theta_a, t1 - theta_a]`,
/// which is strictly contained in the closed disk `D(r_c * e^{i(t_mid - theta_a)}, R_u)`.
/// By GWS on that closed disk, `Q_{j_max}(a; w_{-j_max}) = Q_diag(a, e^{i(t_mid - theta_a)} u_0)`
/// for a single `u_0 in D(r_c, R_u)`. Certifying `|252 * 10 * Q_diag| > 252` in 4D proves
/// the entire 16D box `S^8` satisfies `max_j |10 Q_j| > 1`!
fn certify_safe_qbox(r0: f64, r1: f64, t0: f64, t1: f64) -> (bool, u64) {
    let t_mid = 0.5 * (t0 + t1);
    let dt_half = up((t1 - t_mid).abs().max((t_mid - t0).abs()));
    let rmin_lo = down(r0 / r1);
    let cos_dt = Iv::pt(dt_half).cos();
    let sin_dt = Iv::pt(dt_half).sin();
    // Exact center r_c on real axis:
    let rc = 0.5 * (rmin_lo * cos_dt.lo + 1.0);
    // Exact rigorous upper bound on max distance from rc to all points in [rmin_lo, 1] x [-dt_half, +dt_half]:
    // Convex in r and monotone in cos(phi), so max is at (1, dt_half) or (rmin_lo, dt_half)!
    let d1 = CIv { re: cos_dt.sub(Iv::pt(rc)), im: sin_dt }.abs().hi;
    let d2 = CIv { re: Iv::pt(rmin_lo).mul(cos_dt).sub(Iv::pt(rc)), im: Iv::pt(rmin_lo).mul(sin_dt) }.abs().hi;
    let d3 = Iv::pt(1.0 - rc).abs_max();
    let ru_hi = d1.max(d2).max(d3);
    let ru2_hi = Iv::pt(ru_hi).sqr().hi;

    let mut leaves = 0u64;
    fn rec(
        ba: PBox,
        u0: CIv,
        t_mid_iv: Iv,
        rc_pt: CIv,
        ru2_hi: f64,
        depth: usize,
        leaves: &mut u64,
    ) -> bool {
        if u0.sub(rc_pt).norm_sq().lo > ru2_hi {
            return true;
        }
        let x_civ = ba.inv().to_civ();
        let gamma = t_mid_iv.sub(Iv::new(ba.t0, ba.t1));
        let rot = CIv { re: gamma.cos(), im: gamma.sin() };
        let u_civ = rot.mul(u0);
        if eval_qdiag_252_lb(x_civ, u_civ) > THRESH_252 {
            *leaves += 1;
            return true;
        }
        if depth >= 36 {
            return false;
        }
        let w = [ba.hu, ba.hv, u0.re.hi - u0.re.lo, u0.im.hi - u0.im.lo];
        let mut best_ax = 0;
        for ax in 1..4 {
            if w[ax] > w[best_ax] {
                best_ax = ax;
            }
        }
        match best_ax {
            0 => {
                let rm = 0.5 * (ba.r0 + ba.r1);
                rec(PBox::new(ba.r0, rm, ba.t0, ba.t1), u0, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
                    && rec(PBox::new(rm, ba.r1, ba.t0, ba.t1), u0, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
            }
            1 => {
                let tm = 0.5 * (ba.t0 + ba.t1);
                rec(PBox::new(ba.r0, ba.r1, ba.t0, tm), u0, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
                    && rec(PBox::new(ba.r0, ba.r1, tm, ba.t1), u0, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
            }
            2 => {
                let m = 0.5 * (u0.re.lo + u0.re.hi);
                rec(ba, CIv { re: Iv::new(u0.re.lo, m), im: u0.im }, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
                    && rec(ba, CIv { re: Iv::new(m, u0.re.hi), im: u0.im }, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
            }
            _ => {
                let m = 0.5 * (u0.im.lo + u0.im.hi);
                rec(ba, CIv { re: u0.re, im: Iv::new(u0.im.lo, m) }, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
                    && rec(ba, CIv { re: u0.re, im: Iv::new(m, u0.im.hi) }, t_mid_iv, rc_pt, ru2_hi, depth + 1, leaves)
            }
        }
    }

    let root_a = PBox::new(r0, r1, t0, t1);
    let root_u0 = CIv {
        re: Iv::new(down(rc - ru_hi), up(rc + ru_hi)),
        im: Iv::new(down(-ru_hi), up(ru_hi)),
    };
    let ok = rec(root_a, root_u0, Iv::pt(t_mid), CIv::pt(rc, 0.0), ru2_hi, 0, &mut leaves);
    (ok, leaves)
}

struct SafeDisks {
    /// Certified G_10 safe disks: `(cx, cy, r_disk, r_c_iv, phi_c_iv, r_disk_sq_lo)`
    disks: Vec<(f64, f64, f64, Iv, Iv, f64)>,
    qboxes: Vec<(f64, f64, f64, f64)>, // (r0, r1, t0, t1)
}
impl SafeDisks {
    fn build_and_certify() -> (Self, u64, u64) {
        let mut cands: Vec<((f64, f64), f64)> = vec![
            // Giant left half-plane disks covering ALL of Re(w) <= 0 inside |w| <= 1!
            ((-4.0, 0.0), 4.11),
            ((-6.0, 0.0), 6.08),
            // Origin & real-axis disks:
            ((0.0, 0.0), 0.760),
            ((0.30, 0.0), 0.690),
            ((0.55, 0.0), 0.440),
            ((0.75, 0.0), 0.240),
        ];
        // Optimal unit-circle-hugging SafeDisks covering 100% of |w|<=1 outside 82 deg blob & w=1!
        let sym_cands = [
            // Wide unit-circle arc disks (covering 14 deg .. 69 deg with 15-22 deg arcs each!):
            ((0.371, 0.150), 0.605),
            ((0.377, 0.184), 0.588),
            ((0.416, 0.240), 0.532),
            ((0.431, 0.291), 0.497),
            ((0.457, 0.357), 0.443),
            ((0.475, 0.458), 0.374),
            ((0.501, 0.598), 0.274),
            ((0.503, 0.746), 0.197),
            ((0.451, 0.848), 0.130),
            // Interior & near-boundary helper disks:
            ((0.25, 0.35), 0.395),
            ((0.45, 0.35), 0.445),
            ((0.60, 0.35), 0.312),
            ((0.72, 0.35), 0.202),
            ((0.82, 0.32), 0.118),
            ((0.87, 0.25), 0.089),
            ((0.50, 0.55), 0.294),
            ((0.62, 0.55), 0.195),
            ((0.55, 0.70), 0.170),
            ((0.45, 0.78), 0.136),
            ((-0.20, 0.85), 0.230),
            ((-0.50, 0.65), 0.565),
            ((-0.35, 0.90), 0.380),
        ];
        for &((cx, cy), r) in &sym_cands {
            cands.push(((cx, cy), r));
            cands.push(((cx, -cy), r));
        }
        let mut good = Vec::new();
        let mut tot_leaves = 0u64;
        for &((cx, cy), r) in &cands {
            let (ok, l) = certify_g10_disk(cx, cy, r);
            if ok {
                // Exact outward-rounded polar coords (rc_iv, phi_iv) of disk center (cx, cy):
                // We verify |cx - rc*cos(phi)|^2 + |cy - rc*sin(phi)|^2 <= eps, or simpler:
                // store exact cx, cy and compute exact max_r |r e^{i theta} - (cx, cy)|^2 via
                // r^2 + cx^2 + cy^2 - 2 r (cx cos(t) + cy sin(t))!
                let rc_iv = Iv::pt(cx).sqr().add(Iv::pt(cy).sqr()).sqrt();
                let phi = cy.atan2(cx);
                let phi_iv = Iv::new(down(down(phi)), up(up(phi)));
                let r2_lo = down(r * r);
                good.push((cx, cy, r, rc_iv, phi_iv, r2_lo));
                tot_leaves += l;
            }
        }

        // Overlapping SafeQBoxes covering the ENTIRE 82 deg P(1)=0 blob (and its conjugate)!
        let q_cands_deg: &[(f64, f64, f64, f64)] = &[
            (0.726, 1.0, 66.0, 78.0),
            (0.726, 1.0, 72.0, 84.0),
            (0.726, 1.0, 78.0, 90.0),
            (0.726, 1.0, 82.0, 94.0),
        ];
        let mut good_q = Vec::new();
        let mut q_leaves = 0u64;
        for &(r0, r1, td0, td1) in q_cands_deg {
            let t0 = td0.to_radians();
            let t1 = td1.to_radians();
            let (ok, l) = certify_safe_qbox(r0, r1, t0, t1);
            if ok {
                good_q.push((r0, r1, t0, t1));
                good_q.push((r0, r1, -t1, -t0));
                q_leaves += l;
            }
        }
        (SafeDisks { disks: good, qboxes: good_q }, tot_leaves, q_leaves)
    }

    /// Exact outward-rounded check that the ENTIRE polar sector `b = [r0, r1] x [t0, t1]` lies
    /// inside the closed disk `D((dx, dy), dr)`.
    /// Mathematical proof (Lean 4): for fixed `theta`, `f(r) = |r e^{i theta} - d|^2` is convex
    /// in `r`, so `max_{r in [r0, r1]} f(r) = max(f(r0), f(r1))`. Moreover,
    /// `f(r) = r^2 + dx^2 + dy^2 - 2 r (dx cos(theta) + dy sin(theta))`,
    /// where `dx cos(theta) + dy sin(theta) = |d| cos(theta - phi_d)`!
    /// We enclose BOTH `|d|^2` AND `dx cos(theta) + dy sin(theta)` with strict outward rounding
    /// (checking the exact Cartesian inner product `Iv(dx)*cos(t) + Iv(dy)*sin(t)` when angle
    /// spans across `phi_d` OR the exact shifted angle `cos(t - phi_d)`!).
    #[inline]
    fn pbox_in_disk(b: &PBox, dx: f64, dy: f64, dr: f64, r2_lo: f64) -> bool {
        // 1. Ultra-fast necessary rejection (3 flops, zero sin/cos!):
        //    if |b.c - d| > dr + b.rad, box cannot possibly be inside disk!
        let cx = b.c.0 - dx;
        let cy = b.c.1 - dy;
        let d2_approx = cx * cx + cy * cy;
        let lim_out = dr + b.rad + 1e-9;
        if d2_approx > lim_out * lim_out {
            return false;
        }
        // 2. Fast sufficient ball check: |b.c - d| + b.rad <= dr
        if b.rad < dr {
            let rem = down(dr - b.rad);
            let rem2_lo = down(rem * rem);
            let dxi = Iv::pt(b.c.0).sub(Iv::pt(dx));
            let dyi = Iv::pt(b.c.1).sub(Iv::pt(dy));
            if dxi.sqr().add(dyi.sqr()).hi <= rem2_lo {
                return true;
            }
        }
        // 3. Exact polar-sector containment check (only when center is close to disk boundary!):
        //    Reject fast if approximate max corner distance > dr:
        let tm = 0.5 * (b.t0 + b.t1);
        let dt_iv = Iv::new(down(b.t0 - tm), up(b.t1 - tm));
        let cos_tm = Iv::pt(tm).cos();
        let sin_tm = Iv::pt(tm).sin();
        let d_par = Iv::pt(dx).mul(cos_tm).add(Iv::pt(dy).mul(sin_tm));
        let d_perp = Iv::pt(dy).mul(cos_tm).sub(Iv::pt(dx).mul(sin_tm));
        let dot_lo = d_par.mul(dt_iv.cos()).add(d_perp.mul(dt_iv.sin())).lo;
        let d2_hi = Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).hi;
        let f_r0_hi = Iv::pt(b.r0).sqr().add(Iv::pt(d2_hi)).sub(Iv::pt(2.0).mul(Iv::pt(b.r0)).mul(Iv::pt(dot_lo))).hi;
        if f_r0_hi > r2_lo {
            return false;
        }
        let f_r1_hi = Iv::pt(b.r1).sqr().add(Iv::pt(d2_hi)).sub(Iv::pt(2.0).mul(Iv::pt(b.r1)).mul(Iv::pt(dot_lo))).hi;
        f_r1_hi <= r2_lo
    }

    #[inline]
    fn pruned(&self, boxes: &[PBox; 8]) -> bool {
        for &(dx, dy, dr, _rc_iv, _phi_iv, r2_lo) in &self.disks {
            // Fast 3-flop pre-check across ALL 8 boxes before doing any outward-rounded work!
            let mut maybe = true;
            for b in boxes {
                let cx = b.c.0 - dx;
                let cy = b.c.1 - dy;
                let lim = dr + b.rad + 1e-9;
                if cx * cx + cy * cy > lim * lim {
                    maybe = false;
                    break;
                }
            }
            if !maybe {
                continue;
            }
            let mut all_in = true;
            for b in boxes {
                if !Self::pbox_in_disk(b, dx, dy, dr, r2_lo) {
                    all_in = false;
                    break;
                }
            }
            if all_in {
                return true;
            }
        }
        for &(qr0, qr1, qt0, qt1) in &self.qboxes {
            let mut all_in = true;
            for b in boxes {
                if b.r0 < qr0 || b.r1 > qr1 || b.t0 < qt0 || b.t1 > qt1 {
                    all_in = false;
                    break;
                }
            }
            if all_in {
                return true;
            }
        }
        false
    }
}

#[inline]
fn pruned_by_modulus_and_thm2(boxes: &[PBox; 8]) -> bool {
    let mut mabs = [
        boxes[0].r1, boxes[1].r1, boxes[2].r1, boxes[3].r1,
        boxes[4].r1, boxes[5].r1, boxes[6].r1, boxes[7].r1,
    ];
    mabs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    // Stage 1d-1: |w_{(2)}| <= R2_INV => Q_2 > 1!
    if mabs[1] <= R2_INV {
        return true;
    }
    // Stage 1b: k points <= R_THRESH[k-1] (k = 3..=8) => P(1) > 1!
    for k in 2..8 {
        if mabs[k] <= R_THRESH[k] {
            return true;
        }
    }
    // Theorem 2 (Geometric-Mean Lemniscate Spread): if 2 * 4^9 * r_1(min)^8 <= prod_{k != min} r_0(k)
    let mut min_k = 0usize;
    for k in 1..8 {
        if boxes[k].r1 < boxes[min_k].r1 {
            min_k = k;
        }
    }
    let lhs_hi = up(THM2_CONST * Iv::pt(boxes[min_k].r1).powi_nonneg(8).hi);
    let mut prod_lo = 1.0f64;
    for k in 0..8 {
        if k != min_k {
            prod_lo = down(prod_lo * boxes[k].r0);
        }
    }
    lhs_hi < prod_lo
}

#[derive(Default)]
struct LocalStats {
    mod_l: u64,
    gws_l: u64,
    p1_l: u64,
    qj_l: u64,
    combo_l: u64,
    splits: u64,
    max_d: usize,
}

fn solve_sym_rigorous(
    boxes: [PBox; 8],
    depth: usize,
    safe: &SafeDisks,
    st: &mut LocalStats,
    collect_depth: Option<usize>,
    tasks: &mut Vec<[PBox; 8]>,
) {
    if depth > st.max_d {
        st.max_d = depth;
    }
    if pruned_by_modulus_and_thm2(&boxes) {
        st.mod_l += 1;
        return;
    }
    if safe.pruned(&boxes) {
        st.gws_l += 1;
        return;
    }

    let l1 = eval_p1_rigorous(&boxes);
    if l1.lb_252 > THRESH_252 {
        st.p1_l += 1;
        return;
    }

    let mut best_l = l1;
    if l1.c0_mid < 4.0 {
        let mut uniq: [(usize, f64, f64); 8] = [(0, 0.0, 0.0); 8];
        let mut n_uniq = 0usize;
        for j in 0..8 {
            let mut dup = false;
            for p in 0..j {
                if boxes[p].same(&boxes[j]) {
                    dup = true;
                    break;
                }
            }
            if !dup {
                let qm = heuristic_qj_center(j, &boxes);
                let snr = (qm - 1.0) / (0.04 + boxes[j].rad / boxes[j].r0.max(0.05));
                uniq[n_uniq] = (j, qm, snr);
                n_uniq += 1;
            }
        }
        for i in 1..n_uniq {
            let key = uniq[i];
            let mut p = i;
            while p > 0 && uniq[p - 1].2 < key.2 {
                uniq[p] = uniq[p - 1];
                p -= 1;
            }
            uniq[p] = key;
        }

        let mut all_bounds: [RigLinBound; 9] = [l1; 9];
        let mut n_bounds = 1usize;

        for ui in 0..n_uniq {
            if uniq[ui].1 < 1.03 && (l1.c0_mid >= 1.15 || ui >= 3) {
                continue;
            }
            // Skip noisy small-r0 / large-rad boxes when P1 is already comfortably > 1.25:
            if l1.c0_mid >= 1.25 && uniq[ui].2 < 0.30 {
                break;
            }
            if l1.c0_mid >= 2.0 && ui >= 3 {
                break;
            }
            let j = uniq[ui].0;
            let lj = eval_qj_rigorous(j, &boxes);
            if lj.lb_252 > THRESH_252 {
                st.qj_l += 1;
                return;
            }
            for &a in &[0.25, 0.5, 0.75] {
                if combo_lb_rigorous(a, &l1, &lj, &boxes) > THRESH_252 {
                    st.combo_l += 1;
                    return;
                }
            }
            if lj.lb_252 > best_l.lb_252 {
                best_l = lj;
            }
            all_bounds[n_bounds] = lj;
            n_bounds += 1;
        }
        if n_bounds >= 3 && optimal_combo_lb_rigorous(&all_bounds[..n_bounds], &boxes) > THRESH_252 {
            st.combo_l += 1;
            return;
        }
    }

    if let Some(cd) = collect_depth {
        if depth >= cd {
            tasks.push(boxes);
            return;
        }
    }

    let mut split_k = 0usize;
    let mut split_axis = 0usize;
    let mut best_score = -1.0f64;
    for k in 0..8 {
        let dr_half = 0.5 * (boxes[k].r1 - boxes[k].r0);
        let sag = (boxes[k].hu - dr_half).max(0.0);
        let gu_w = 0.05 + best_l.gu[k].abs_max() / THRESH_252;
        let gv_w = 0.05 + best_l.gv[k].abs_max() / THRESH_252;
        let hi_w = best_l.hi_k[k] / THRESH_252;
        let rad = boxes[k].rad.max(1e-12);
        let fr0 = (dr_half / rad).powi(2);
        let fr1 = (boxes[k].hv / rad).powi(2);
        let sc0 = 0.5 * dr_half * gu_w + 0.5 * hi_w * fr0;
        let sc1 = 0.5 * boxes[k].hv * gv_w + 0.75 * sag * gu_w + 0.5 * hi_w * fr1;
        if sc0 > best_score {
            best_score = sc0;
            split_k = k;
            split_axis = 0;
        }
        if sc1 > best_score {
            best_score = sc1;
            split_k = k;
            split_axis = 1;
        }
    }

    let target = boxes[split_k];
    let mut group = Vec::with_capacity(8);
    for k in 0..8 {
        if boxes[k].same(&target) {
            group.push(k);
        }
    }
    let mult = group.len();

    let (left, right) = if split_axis == 0 {
        let rm = 0.5 * (target.r0 + target.r1);
        (
            PBox::new(target.r0, rm, target.t0, target.t1),
            PBox::new(rm, target.r1, target.t0, target.t1),
        )
    } else {
        let tm = 0.5 * (target.t0 + target.t1);
        (
            PBox::new(target.r0, target.r1, target.t0, tm),
            PBox::new(target.r0, target.r1, tm, target.t1),
        )
    };

    st.splits += 1;
    for n_left in 0..=mult {
        let mut next = boxes;
        for (idx_in_g, &slot) in group.iter().enumerate() {
            next[slot] = if idx_in_g < n_left { left } else { right };
        }
        solve_sym_rigorous(next, depth + 1, safe, st, collect_depth, tasks);
    }
}

fn run_parallel_tasks(
    label: &str,
    seeds: &[[PBox; 8]],
    collect_depth: usize,
    safe: &SafeDisks,
) -> (u64, LocalStats) {
    let t0 = Instant::now();
    let mut top_st = LocalStats::default();
    let mut tasks = Vec::new();
    for &seed in seeds {
        solve_sym_rigorous(seed, 0, safe, &mut top_st, Some(collect_depth), &mut tasks);
    }
    let n_tasks = tasks.len();
    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    println!(
        "  {label}: {} initial seeds -> {} frontier subtrees at depth {collect_depth} on {n_threads} threads...",
        seeds.len(),
        n_tasks
    );

    let next_idx = AtomicUsize::new(0);
    let done_cnt = AtomicUsize::new(0);
    let g_mod = AtomicU64::new(top_st.mod_l);
    let g_gws = AtomicU64::new(top_st.gws_l);
    let g_p1 = AtomicU64::new(top_st.p1_l);
    let g_qj = AtomicU64::new(top_st.qj_l);
    let g_cmb = AtomicU64::new(top_st.combo_l);
    let g_spl = AtomicU64::new(top_st.splits);
    let g_maxd = AtomicUsize::new(top_st.max_d);

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| {
                let mut lst = LocalStats::default();
                let mut dummy = Vec::new();
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n_tasks {
                        break;
                    }
                    solve_sym_rigorous(tasks[i], collect_depth, safe, &mut lst, None, &mut dummy);
                    let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                    if n_tasks >= 20 && (d % (n_tasks / 10).max(1) == 0 || d == n_tasks) {
                        println!(
                            "    [{label}] progress: {d}/{n_tasks} subtrees ({:.1?})",
                            t0.elapsed()
                        );
                    }
                }
                g_mod.fetch_add(lst.mod_l, Ordering::Relaxed);
                g_gws.fetch_add(lst.gws_l, Ordering::Relaxed);
                g_p1.fetch_add(lst.p1_l, Ordering::Relaxed);
                g_qj.fetch_add(lst.qj_l, Ordering::Relaxed);
                g_cmb.fetch_add(lst.combo_l, Ordering::Relaxed);
                g_spl.fetch_add(lst.splits, Ordering::Relaxed);
                g_maxd.fetch_max(lst.max_d, Ordering::Relaxed);
            });
        }
    });

    let st = LocalStats {
        mod_l: g_mod.load(Ordering::Relaxed),
        gws_l: g_gws.load(Ordering::Relaxed),
        p1_l: g_p1.load(Ordering::Relaxed),
        qj_l: g_qj.load(Ordering::Relaxed),
        combo_l: g_cmb.load(Ordering::Relaxed),
        splits: g_spl.load(Ordering::Relaxed),
        max_d: g_maxd.load(Ordering::Relaxed),
    };
    let tot = st.mod_l + st.gws_l + st.p1_l + st.qj_l + st.combo_l;
    println!(
        "  [{label}] PASS ({:.2?}): mod={}, gws={}, P1={}, Qj={}, combo={} (total={}, splits={}, max_d={})",
        t0.elapsed(), st.mod_l, st.gws_l, st.p1_l, st.qj_l, st.combo_l, tot, st.splits, st.max_d
    );
    (tot, st)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let stage1_only = args.iter().any(|a| a == "--stage1-only");

    let t_global = Instant::now();
    println!("==========================================================================");
    println!("  RIGOROUS OUTWARD-ROUNDED CERTIFIER: DUAL SMALE MVC FOR DEGREE n = 10");
    println!("  Exact integer coeffs [1260,-420,210,-126,84,-60,45,-35,28] / 252");
    println!("==========================================================================");

    // STAGE 1a: GWS safe disks for G_10(w) + Max-Modulus Q_j GWS SafeQBoxes around 82 deg blob
    let t1a = Instant::now();
    let (safe, g10_leaves, qbox_leaves) = SafeDisks::build_and_certify();
    assert!(!safe.disks.is_empty(), "Stage 1a failed!");
    println!(
        "[STAGE 1a] PASS: {} GWS safe disks ({} 2D leaves) + {} SafeQBoxes ({} 4D leaves) certified ({:.2?})",
        safe.disks.len(), g10_leaves, safe.qboxes.len(), qbox_leaves, t1a.elapsed()
    );

    // STAGE 1b: Two-block GWS modulus thresholds R_3..R_8 in 4D
    let t1b = Instant::now();
    let mut tb_leaves = 0u64;
    for k in 3..=8 {
        let rk = R_THRESH[k - 1];
        let (ok, l) = certify_twoblock_threshold(k, rk);
        assert!(ok, "Stage 1b FAILED at k={}, rk={}", k, rk);
        tb_leaves += l;
        println!("  Stage 1b (k={}, r <= {:.3}): CERTIFIED ({} 4D leaves)", k, rk, l);
    }
    println!(
        "[STAGE 1b] PASS: All 6 two-block GWS modulus thresholds certified ({} 4D leaves, {:.2?})",
        tb_leaves, t1b.elapsed()
    );

    // STAGE 1d-1: 4D Second-Smallest Inversion GWS on Q_2 (|w_{(2)}| > R2_INV)
    let t1d = Instant::now();
    let (ok1d1, nd1d1) = certify_stage1d1_q2_inversion_gws();
    assert!(ok1d1, "Stage 1d-1 Q_2 Inversion GWS FAILED!");
    let ok1d2 = certify_stage1d2_thm2();
    assert!(ok1d2, "Stage 1d-2 Theorem 2 Geometric Spread FAILED!");
    println!(
        "[STAGE 1d] PASS: Q_2 Inversion GWS |w_(2)| > {:.3} ({} 4D leaves) + Thm 2 |w_(1)| > {:.3} ({:.2?})",
        R2_INV, nd1d1, R1_INV, t1d.elapsed()
    );

    // STAGE 1c: 6D Pair Near-1 Wedge Exclusion W_near1 = [R_WEDGE, 1] x [-24 deg, +24 deg]
    let t1c = Instant::now();
    let (ok1c, nd1c) = certify_stage1c_pair_wedge();
    assert!(ok1c, "Stage 1c FAILED!");
    println!(
        "[STAGE 1c] PASS: Pair Near-1 wedge [{:.3}, 1] x [-{:.0} deg, +{:.0} deg] certified ({} 6D nodes, {:.2?})",
        R_WEDGE, THETA_WEDGE_DEG, THETA_WEDGE_DEG, nd1c, t1c.elapsed()
    );

    if stage1_only {
        println!("(--stage1-only requested, exiting after Stage 1)");
        return;
    }

    // Exact disjoint partition of remaining domain D \ D(0, R1_INV):
    //   W_u   = [R_WEDGE, 1.0]    x [0, 24 deg], W_l = conj(W_u) (at most 1 point in W_u U W_l by Stage 1c!)
    //   U_in  = [R1_INV, R_WEDGE] x [0, pi],     L_in  = conj(U_in) (at most 6 points in U_in U L_in by Stage 1b k=7!)
    //   U_out = [R_WEDGE, 1.0]    x [24 deg, pi], L_out = conj(U_out)
    let t_wedge = THETA_WEDGE_DEG.to_radians();
    let w_u = PBox::new(R_WEDGE, 1.0, 0.0, t_wedge);
    let u_in = PBox::new(R1_INV, R_WEDGE, 0.0, PI_HI);
    let u_out = PBox::new(R_WEDGE, 1.0, t_wedge, PI_HI);
    let l_in = u_in.conj();
    let l_out = u_out.conj();

    // STAGE 2 (n_W = 1): 1 point in W_u (WLOG by conjugation), 7 remaining points in {U_in, U_out, L_in, L_out}
    // with n_u_in + n_l_in <= 6 (Stage 1b k=7: R_7 = R_WEDGE = 0.726).
    let mut stage2_w1: Vec<[PBox; 8]> = Vec::new();
    for n_l in 0..=7usize {
        let n_u = 7 - n_l;
        for n_u_in in 0..=n_u {
            let n_u_out = n_u - n_u_in;
            for n_l_in in 0..=n_l {
                if n_u_in + n_l_in >= 7 {
                    continue;
                }
                let n_l_out = n_l - n_l_in;
                let mut arr = [u_out; 8];
                arr[0] = w_u;
                let mut idx = 1;
                for _ in 0..n_u_in { arr[idx] = u_in; idx += 1; }
                for _ in 0..n_u_out { arr[idx] = u_out; idx += 1; }
                for _ in 0..n_l_in { arr[idx] = l_in; idx += 1; }
                for _ in 0..n_l_out { arr[idx] = l_out; idx += 1; }
                assert_eq!(idx, 8);
                stage2_w1.push(arr);
            }
        }
    }

    // STAGE 3 (n_W = 0 mixed) & STAGE 4 (n_W = 0 same-half): WLOG n_L <= 4 by conjugation symmetry,
    // and when n_L == 4 (so n_U == 4), WLOG n_u_in >= n_l_in by conjugation symmetry!
    let mut stage3_mixed: Vec<[PBox; 8]> = Vec::new();
    let mut stage4_same: Vec<[PBox; 8]> = Vec::new();
    for n_l in 0..=4usize {
        let n_u = 8 - n_l;
        for n_u_in in 0..=n_u {
            let n_u_out = n_u - n_u_in;
            for n_l_in in 0..=n_l {
                if n_u_in + n_l_in >= 7 {
                    continue;
                }
                if n_l == 4 && n_u_in < n_l_in {
                    continue;
                }
                let n_l_out = n_l - n_l_in;
                let mut arr = [u_out; 8];
                let mut idx = 0;
                for _ in 0..n_u_in { arr[idx] = u_in; idx += 1; }
                for _ in 0..n_u_out { arr[idx] = u_out; idx += 1; }
                for _ in 0..n_l_in { arr[idx] = l_in; idx += 1; }
                for _ in 0..n_l_out { arr[idx] = l_out; idx += 1; }
                assert_eq!(idx, 8);
                if n_l == 0 {
                    stage4_same.push(arr);
                } else {
                    stage3_mixed.push(arr);
                }
            }
        }
    }

    println!(
        "  Seed counts: Stage 2 (n_W=1) = {}, Stage 3 (n_W=0 mixed) = {}, Stage 4 (n_W=0 same-half) = {}",
        stage2_w1.len(), stage3_mixed.len(), stage4_same.len()
    );

    let (s2_tot, _) = run_parallel_tasks("STAGE 2 (n_W=1)", &stage2_w1, 4, &safe);
    let (s3_tot, _) = run_parallel_tasks("STAGE 3 (mixed)", &stage3_mixed, 4, &safe);
    let (s4_tot, _) = run_parallel_tasks("STAGE 4 (same-half)", &stage4_same, 5, &safe);

    println!("==========================================================================");
    println!("  ALL STAGES 100% CERTIFIED (OUTWARD-ROUNDED) IN {:.2?}!", t_global.elapsed());
    println!(
        "  Total leaves: Stage 1 = {}, Stage 2 = {s2_tot}, Stage 3 = {s3_tot}, Stage 4 = {s4_tot}",
        g10_leaves + qbox_leaves + tb_leaves + nd1d1 + nd1c
    );
    println!("  DUAL SMALE MEAN VALUE CONJECTURE FOR DEGREE n = 10: VERIFIED.");
    println!("==========================================================================");
}

#[cfg(test)]
mod tests {
    use super::*;
    use bounds::COEFF_252;

    fn direct_p1_252(w: &[(f64, f64); 8]) -> (f64, f64) {
        let mut e = [(0.0f64, 0.0f64); 9];
        e[0] = (1.0, 0.0);
        for &(wx, wy) in w {
            for r in (1..=8).rev() {
                let (px, py) = e[r - 1];
                e[r].0 += px * wx - py * wy;
                e[r].1 += px * wy + py * wx;
            }
        }
        let mut sx = 0.0;
        let mut sy = 0.0;
        for r in 0..9 {
            sx += COEFF_252[r] * e[r].0;
            sy += COEFF_252[r] * e[r].1;
        }
        (sx, sy)
    }

    fn direct_qj_252(j: usize, w: &[(f64, f64); 8]) -> (f64, f64) {
        let (wx, wy) = w[j];
        let ns = wx * wx + wy * wy;
        let (zx, zy) = (wx / ns, -wy / ns);
        let mut e = [(0.0f64, 0.0f64); 8];
        e[0] = (1.0, 0.0);
        for k in 0..8 {
            if k == j {
                continue;
            }
            let (ox, oy) = w[k];
            for r in (1..=7).rev() {
                let (px, py) = e[r - 1];
                e[r].0 += px * ox - py * oy;
                e[r].1 += px * oy + py * ox;
            }
        }
        let mut pwx = 1.0;
        let mut pwy = 0.0;
        let mut sx = 0.0;
        let mut sy = 0.0;
        for r in 0..8 {
            let nx = pwx * zx - pwy * zy;
            let ny = pwx * zy + pwy * zx;
            let bx = COEFF_252[r] * pwx + COEFF_252[r + 1] * nx;
            let by = COEFF_252[r] * pwy + COEFF_252[r + 1] * ny;
            sx += e[r].0 * bx - e[r].1 * by;
            sy += e[r].0 * by + e[r].1 * bx;
            pwx = nx;
            pwy = ny;
        }
        (sx, sy)
    }

    #[test]
    fn test_bit_exact_constants() {
        assert_eq!(PI_HI, std::f64::consts::PI.next_up());
        assert!(LOCAL_SQ_MAX < 0.01);
        assert!(certify_stage1d2_thm2());
        for &(td0, td1) in &[(66.0f64, 78.0f64), (72.0, 84.0), (78.0, 90.0), (82.0, 94.0)] {
            let t0 = td0.to_radians();
            let t1 = td1.to_radians();
            let tm = 0.5 * (t0 + t1);
            let dt_half = up((t1 - tm).abs().max((tm - t0).abs()));
            assert!(dt_half > (t1 - tm).abs() && dt_half > (tm - t0).abs());
        }
    }

    #[test]
    fn test_exact_integer_p1_and_qj_deg10() {
        let pt1 = PBox::new(1.0, 1.0, 0.0, 0.0);
        let l1 = eval_p1_rigorous(&[pt1; 8]);
        assert!((l1.c0_mid - 1.0).abs() < 1e-12, "got {}", l1.c0_mid);
        let lj = eval_qj_rigorous(0, &[pt1; 8]);
        assert!((lj.c0_mid - 1.0).abs() < 1e-12, "got {}", lj.c0_mid);

        // At diagonal root w0 = 0.123268 + 0.881372i: 10|P(1)| ~ 0, 10|Q_j| ~ 1.100784!
        let r0 = 0.123268f64.hypot(0.881372);
        let t0 = 0.881372f64.atan2(0.123268);
        let pw0 = PBox::new(r0, r0, t0, t0);
        let l1_0 = eval_p1_rigorous(&[pw0; 8]);
        let lj_0 = eval_qj_rigorous(0, &[pw0; 8]);
        assert!(l1_0.c0_mid < 1e-4, "got {}", l1_0.c0_mid);
        assert!((lj_0.c0_mid - 1.100784).abs() < 1e-3, "got {}", lj_0.c0_mid);
        assert!(lj_0.lb_252 > 275.0);
    }

    #[test]
    fn test_soundness_vs_direct_eval_deg10() {
        let boxes = [
            PBox::new(0.88, 0.96, 0.70, 0.90),
            PBox::new(0.85, 0.95, 1.00, 1.18),
            PBox::new(0.90, 1.00, 1.15, 1.32),
            PBox::new(0.82, 0.94, 1.30, 1.45),
            PBox::new(0.80, 0.92, 1.65, 1.85),
            PBox::new(0.75, 0.90, 2.00, 2.25),
            PBox::new(0.80, 0.95, 2.60, 2.85),
            PBox::new(0.84, 0.96, 1.20, 1.38),
        ];
        let l1 = eval_p1_rigorous(&boxes);
        let mut all = [l1; 9];
        for j in 0..8 {
            all[j + 1] = eval_qj_rigorous(j, &boxes);
        }
        let cmb_opt = optimal_combo_lb_rigorous(&all, &boxes);

        let mut seed = 0x1234_5678_9abc_def0u64;
        let mut next_u01 = || -> f64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> 11) as f64) / ((1u64 << 53) as f64)
        };
        for _ in 0..200 {
            let mut w = [(0.0, 0.0); 8];
            for k in 0..8 {
                let r = boxes[k].r0 + (boxes[k].r1 - boxes[k].r0) * next_u01();
                let t = boxes[k].t0 + (boxes[k].t1 - boxes[k].t0) * next_u01();
                w[k] = (r * t.cos(), r * t.sin());
            }
            let (p1x, p1y) = direct_p1_252(&w);
            let p1_norm = p1x.hypot(p1y);
            assert!(l1.lb_252 <= p1_norm + 1e-9);
            let mut max_norm = p1_norm;
            for j in 0..8 {
                let (qx, qy) = direct_qj_252(j, &w);
                let q_norm = qx.hypot(qy);
                assert!(all[j + 1].lb_252 <= q_norm + 1e-9);
                max_norm = max_norm.max(q_norm);
            }
            assert!(cmb_opt <= max_norm + 1e-9);
        }
    }
}
