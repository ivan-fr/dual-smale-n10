//! Exact-integer-coefficient, 100% outward-rounded interval bounds for Dual Smale MVC at n = 10.
//!
//! Every polynomial is evaluated directly from the exact integer coefficients
//!   252 * 10 * (-1)^m / ((m + 1)(m + 2)) = [1260, -420, 210, -126, 84, -60, 45, -35, 28]
//! (since lcm(2, 6, 12, 20, 30, 42, 56, 72, 90) = 2520 = 10 * 252),
//! with zero quadrature approximations and strict IEEE-754 outward rounding throughout.

use crate::interval::{down, up, CIv, Iv, PBox};

#[derive(Clone, Copy, Debug)]
struct CBall {
    re: f64,
    im: f64,
    err: f64,
}

const RAD_EPS: f64 = 4.5e-16; // > 4 * 2^-53
const RAD_TINY: f64 = 1e-300; // >> 6 * 2^-1074
const UP_MUL: f64 = 1.000000000000004; // > 1 + 16 * 2^-53 (strictly upward for all nonneg finite f64!)
const SQRT_FLOOR: f64 = 1e-150; // >> 2^-536 (covers subnormal sqrt underflow)

#[inline]
fn up_pos(x: f64) -> f64 {
    x * UP_MUL + RAD_TINY
}

impl CBall {
    #[inline]
    const fn zero() -> Self {
        Self { re: 0.0, im: 0.0, err: 0.0 }
    }
    #[inline]
    const fn pt(re: f64, im: f64) -> Self {
        Self { re, im, err: 0.0 }
    }
    #[inline]
    fn add(self, o: Self) -> Self {
        let re = self.re + o.re;
        let im = self.im + o.im;
        let rnd = RAD_EPS * (re.abs() + im.abs()) + RAD_TINY;
        let err = up_pos((self.err + o.err) + rnd);
        Self { re, im, err }
    }
    #[inline]
    fn mul_pt(self, cx: f64, cy: f64, c_abs_hi: f64) -> Self {
        let p1 = self.re * cx;
        let p2 = self.im * cy;
        let p3 = self.re * cy;
        let p4 = self.im * cx;
        let re = p1 - p2;
        let im = p3 + p4;
        let mag = p1.abs() + p2.abs() + p3.abs() + p4.abs();
        let rnd = RAD_EPS * mag + RAD_TINY;
        let err = up_pos(self.err * c_abs_hi + rnd);
        Self { re, im, err }
    }
    #[inline]
    fn abs_hi(self) -> f64 {
        let mid = (self.re * self.re + self.im * self.im).sqrt();
        up(up(mid * UP_MUL + SQRT_FLOOR) + self.err)
    }
    #[inline]
    fn to_civ(self) -> CIv {
        CIv {
            re: Iv::new(down(self.re - self.err), up(self.re + self.err)),
            im: Iv::new(down(self.im - self.err), up(self.im + self.err)),
        }
    }
}

pub const COEFF_252: [f64; 9] = [1260.0, -420.0, 210.0, -126.0, 84.0, -60.0, 45.0, -35.0, 28.0];
pub const THRESH_252: f64 = 252.0;

/// 252 * 10 * G_10(w) = sum_{m=0}^8 COEFF_252[m] * binom(8, m) * w^m
pub const G10_252: [f64; 9] = [
    1260.0, -3360.0, 5880.0, -7056.0, 5880.0, -3360.0, 1260.0, -280.0, 28.0,
];

/// Exact binomial table for n <= 8
pub const BINOM: [[f64; 9]; 9] = [
    [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 2.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 3.0, 3.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 4.0, 6.0, 4.0, 1.0, 0.0, 0.0, 0.0, 0.0],
    [1.0, 5.0, 10.0, 10.0, 5.0, 1.0, 0.0, 0.0, 0.0],
    [1.0, 6.0, 15.0, 20.0, 15.0, 6.0, 1.0, 0.0, 0.0],
    [1.0, 7.0, 21.0, 35.0, 35.0, 21.0, 7.0, 1.0, 0.0],
    [1.0, 8.0, 28.0, 56.0, 70.0, 56.0, 28.0, 8.0, 1.0],
];

/// Rigorous linearized lower bound on a scaled complex functional `F(w)` (threshold `252.0`).
#[derive(Clone, Copy)]
pub struct RigLinBound {
    pub c0_lo: f64,
    pub c0_mid: f64,
    pub gu: [Iv; 8],
    pub gv: [Iv; 8],
    pub hi_hi: f64,
    pub hi_k: [f64; 8], // UNTRUSTED splitting-heuristic only: higher-order error attribution per var
    pub lb_252: f64,
}

#[inline]
fn safe_unit_dir(c0: CIv) -> (f64, f64) {
    let mx = 0.5 * (c0.re.lo + c0.re.hi);
    let my = 0.5 * (c0.im.lo + c0.im.hi);
    let norm = mx.hypot(my);
    if norm <= 1e-12 {
        return (1.0, 0.0);
    }
    let s = (1.0 - 1e-12) / norm;
    let dx = mx * s;
    let dy = -my * s;
    if Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).hi <= 1.0 {
        (dx, dy)
    } else {
        let n_hi = Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).sqrt().hi;
        let dx2 = down(dx / n_hi).min(dx / n_hi);
        let dy2 = down(dy / n_hi).min(dy / n_hi);
        if Iv::pt(dx2).sqr().add(Iv::pt(dy2).sqr()).hi <= 1.0 {
            (dx2, dy2)
        } else {
            (1.0, 0.0)
        }
    }
}

/// Fast heuristic (UNTRUSTED, ordering only!) center evaluation of `10 * |P(zeta_{j+2}) / zeta_{j+2}|`.
#[inline]
pub fn heuristic_qj_center(j: usize, boxes: &[PBox; 8]) -> f64 {
    let (cx, cy) = boxes[j].c;
    let ns = cx * cx + cy * cy;
    if ns <= 1e-12 {
        return 1e9;
    }
    let inv_x = cx / ns;
    let inv_y = -cy / ns;
    let mut er = [(0.0f64, 0.0f64); 8];
    er[0] = (1.0, 0.0);
    for k in 0..8 {
        if k == j {
            continue;
        }
        let (wx, wy) = boxes[k].c;
        for r in (1..=7).rev() {
            let (px, py) = er[r - 1];
            er[r].0 += px * wx - py * wy;
            er[r].1 += px * wy + py * wx;
        }
    }
    let mut pwx = 1.0;
    let mut pwy = 0.0;
    let mut sx = 0.0;
    let mut sy = 0.0;
    for r in 0..8 {
        let nx = pwx * inv_x - pwy * inv_y;
        let ny = pwx * inv_y + pwy * inv_x;
        let ax = COEFF_252[r] * pwx + COEFF_252[r + 1] * nx;
        let ay = COEFF_252[r] * pwy + COEFF_252[r + 1] * ny;
        sx += er[r].0 * ax - er[r].1 * ay;
        sy += er[r].0 * ay + er[r].1 * ax;
        pwx = nx;
        pwy = ny;
    }
    sx.hypot(sy) / THRESH_252
}

/// Rigorous outward-rounded exact-integer directional Taylor lower bound for `252 * 10 * P(1)`.
pub fn eval_p1_rigorous(boxes: &[PBox; 8]) -> RigLinBound {
    let mut cur = [[CBall::zero(); 9]; 256];
    for d in 0..9 {
        cur[0][d] = CBall::pt(COEFF_252[d], 0.0);
    }
    let mut sz = 1usize;
    for k in 0..8 {
        let (cx, cy) = boxes[k].c;
        let c_abs_hi = Iv::pt(cx).sqr().add(Iv::pt(cy).sqr()).sqrt().hi;
        let max_d = 8 - k;
        for m in (0..sz).rev() {
            for d in 0..max_d {
                let v0 = cur[m][d];
                let v1 = cur[m][d + 1];
                cur[m][d] = v0.add(v1.mul_pt(cx, cy, c_abs_hi));
                cur[m | sz][d] = v1;
            }
        }
        sz <<= 1;
    }

    let c0_civ = cur[0][0].to_civ();
    let mut dir_pt = safe_unit_dir(c0_civ);
    let mut dir = CIv::pt(dir_pt.0, dir_pt.1);

    let mut c0_lo = dir.mul(c0_civ).re.lo;
    let c0_mid = cur[0][0].re.hypot(cur[0][0].im) / THRESH_252;

    let mut gu = [Iv::pt(0.0); 8];
    let mut gv = [Iv::pt(0.0); 8];
    let mut lin_err_hi = 0.0f64;
    for k in 0..8 {
        let rot_k = CIv::pt(boxes[k].rot.0, boxes[k].rot.1);
        let ck = dir.mul(cur[1 << k][0].to_civ()).mul(rot_k);
        gu[k] = ck.re;
        gv[k] = ck.im.neg();
        let term_u = up(gu[k].abs_max() * boxes[k].hu);
        let term_v = up(gv[k].abs_max() * boxes[k].hv);
        lin_err_hi = up(lin_err_hi + up(term_u + term_v));
    }

    let mut rprod_hi = [1.0f64; 256];
    for m in 1..256usize {
        let lsb = m & (!m + 1);
        let k = lsb.trailing_zeros() as usize;
        rprod_hi[m] = up(rprod_hi[m ^ lsb] * boxes[k].rad);
    }
    let mut hi_hi = 0.0f64;
    let mut hi_deg3_hi = 0.0f64;
    let mut hi_k = [0.0f64; 8];
    for m in 1..256usize {
        let pc = m.count_ones();
        if pc >= 2 {
            let term = up(cur[m][0].abs_hi() * rprod_hi[m]);
            hi_hi = up(hi_hi + term);
            if pc >= 3 {
                hi_deg3_hi = up(hi_deg3_hi + term);
            }
            let mut bits = m;
            while bits != 0 {
                let k = bits.trailing_zeros() as usize;
                hi_k[k] += term;
                bits &= bits - 1;
            }
        }
    }
    let mut lb_252 = down(down(c0_lo - lin_err_hi) - hi_hi);

    // Optimal supporting-hyperplane direction search (100% UNTRUSTED heuristic for choosing unit
    // vector `dir_opt`, then strictly verified with outward-rounded `|dir_opt| <= 1`!).
    // Separating a tilted zonotope `c0 + sum g_k (u_k + i v_k)` from the origin can gain 2x+!
    if lb_252 <= THRESH_252 && c0_mid > 1.02 {
        let cx0 = cur[0][0].re;
        let cy0 = cur[0][0].im;
        let mut gx = [0.0f64; 8];
        let mut gy = [0.0f64; 8];
        for k in 0..8 {
            let rx = boxes[k].rot.0;
            let ry = boxes[k].rot.1;
            let mr = cur[1 << k][0].re;
            let mi = cur[1 << k][0].im;
            gx[k] = mr * rx - mi * ry;
            gy[k] = mr * ry + mi * rx;
        }
        let eval_ang = |ang: f64| -> f64 {
            let dx = ang.cos();
            let dy = ang.sin();
            let mut val = dx * cx0 - dy * cy0;
            for k in 0..8 {
                let re_g = dx * gx[k] - dy * gy[k];
                let im_g = dx * gy[k] + dy * gx[k];
                val -= re_g.abs() * boxes[k].hu + im_g.abs() * boxes[k].hv;
            }
            val
        };
        let base_ang = (-cy0).atan2(cx0);
        let mut best_ang = base_ang;
        let mut best_val = eval_ang(base_ang);
        let mut step = 0.35f64;
        for _ in 0..7 {
            let a_p = best_ang + step;
            let v_p = eval_ang(a_p);
            let a_m = best_ang - step;
            let v_m = eval_ang(a_m);
            if v_p > best_val && v_p >= v_m {
                best_val = v_p;
                best_ang = a_p;
            } else if v_m > best_val {
                best_val = v_m;
                best_ang = a_m;
            } else {
                step *= 0.5;
            }
        }
        if best_ang != base_ang && best_val > (c0_lo - lin_err_hi) + 1.0 {
            let dx = best_ang.cos() * (1.0 - 1e-12);
            let dy = best_ang.sin() * (1.0 - 1e-12);
            if Iv::pt(dx).sqr().add(Iv::pt(dy).sqr()).hi <= 1.0 {
                let dir2 = CIv::pt(dx, dy);
                let c0_lo2 = dir2.mul(c0_civ).re.lo;
                let mut gu2 = [Iv::pt(0.0); 8];
                let mut gv2 = [Iv::pt(0.0); 8];
                let mut lin2_hi = 0.0f64;
                for k in 0..8 {
                    let rot_k = CIv::pt(boxes[k].rot.0, boxes[k].rot.1);
                    let ck = dir2.mul(cur[1 << k][0].to_civ()).mul(rot_k);
                    gu2[k] = ck.re;
                    gv2[k] = ck.im.neg();
                    let tu = up(gu2[k].abs_max() * boxes[k].hu);
                    let tv = up(gv2[k].abs_max() * boxes[k].hv);
                    lin2_hi = up(lin2_hi + up(tu + tv));
                }
                let lb2 = down(down(c0_lo2 - lin2_hi) - hi_hi);
                if lb2 > lb_252 {
                    dir_pt = (dx, dy);
                    let _ = dir_pt;
                    dir = dir2;
                    c0_lo = c0_lo2;
                    gu = gu2;
                    gv = gv2;
                    lb_252 = lb2;
                }
            }
        }
    }

    // If first-order Taylor did not already certify > 252 and center > 1.05, apply the exact
    // outward-rounded McCormick bilinear envelope on all 28*4 = 112 degree-2 terms!
    // Soundness theorem (Lean 4 `mccormick_bilinear_lb`): for any x_a, x_b in [-1, 1],
    // s_a, s_b in {-1, +1}, c in c_iv, and 0 <= alpha <= s_a * s_b * c:
    //   c * x_a * x_b >= -c_iv.abs_max() + alpha * (s_a * x_a + s_b * x_b).
    if lb_252 <= THRESH_252 && c0_mid > 1.05 {
        // Normalized linear intervals in x_k = du_k / hu_k in [-1, 1], y_k = dv_k / hv_k in [-1, 1]:
        let mut lin16 = [Iv::pt(0.0); 16];
        let mut sgn16 = [1.0f64; 16];
        let mut rots = [CIv::zero(); 8];
        for k in 0..8 {
            lin16[k] = gu[k].scale(boxes[k].hu);
            lin16[8 + k] = gv[k].scale(boxes[k].hv);
            sgn16[k] = if 0.5 * (lin16[k].lo + lin16[k].hi) >= 0.0 { -1.0 } else { 1.0 };
            sgn16[8 + k] = if 0.5 * (lin16[8 + k].lo + lin16[8 + k].hi) >= 0.0 { -1.0 } else { 1.0 };
            rots[k] = CIv::pt(boxes[k].rot.0, boxes[k].rot.1);
        }
        let mut deg2_const_hi = 0.0f64;
        for i in 0..8 {
            let hui = boxes[i].hu;
            let hvi = boxes[i].hv;
            let dir_ri = dir.mul(rots[i]);
            for j in (i + 1)..8 {
                let m = (1usize << i) | (1usize << j);
                let g = dir_ri.mul(rots[j]).mul(cur[m][0].to_civ());
                let huj = boxes[j].hu;
                let hvj = boxes[j].hv;
                // Re(g * (u_i + i v_i) * (u_j + i v_j))
                //   = g.re * u_i u_j - g.re * v_i v_j - g.im * u_i v_j - g.im * v_i u_j
                let terms: [(usize, usize, Iv); 4] = [
                    (i, j, g.re.mul(Iv::pt(hui).mul(Iv::pt(huj)))),
                    (8 + i, 8 + j, g.re.neg().mul(Iv::pt(hvi).mul(Iv::pt(hvj)))),
                    (i, 8 + j, g.im.neg().mul(Iv::pt(hui).mul(Iv::pt(hvj)))),
                    (8 + i, j, g.im.neg().mul(Iv::pt(hvi).mul(Iv::pt(huj)))),
                ];
                for &(a, b, civ) in &terms {
                    deg2_const_hi = up(deg2_const_hi + civ.abs_max());
                    let prod_s = sgn16[a] * sgn16[b];
                    let c_safe = if prod_s > 0.0 { civ.lo } else { -civ.hi };
                    if c_safe > 0.0 {
                        // Exact f64 heuristic alpha in [0, c_safe] capped by remaining linear slack:
                        let mid_a = 0.5 * (lin16[a].lo + lin16[a].hi);
                        let mid_b = 0.5 * (lin16[b].lo + lin16[b].hi);
                        let slack_a = (-mid_a * sgn16[a]).max(0.0);
                        let slack_b = (-mid_b * sgn16[b]).max(0.0);
                        let alpha = c_safe.min(slack_a).min(slack_b);
                        if alpha > 0.0 {
                            lin16[a] = lin16[a].add(Iv::pt(alpha * sgn16[a]));
                            lin16[b] = lin16[b].add(Iv::pt(alpha * sgn16[b]));
                        }
                    }
                }
            }
        }
        let mut lin_mc_hi = 0.0f64;
        for q in 0..16 {
            lin_mc_hi = up(lin_mc_hi + lin16[q].abs_max());
        }
        let mc_hi = up(deg2_const_hi + hi_deg3_hi);
        let lb_mc = down(down(c0_lo - lin_mc_hi) - mc_hi);
        if lb_mc > lb_252 {
            lb_252 = lb_mc;
        }
    }

    RigLinBound { c0_lo, c0_mid, gu, gv, hi_hi, hi_k, lb_252 }
}

/// Shift a degree-8 complex polynomial `sum_{p=0}^8 a[p] * w^p` around exact point `(cx, cy)`.
#[inline]
fn shift_poly8_ball(a: &[f64; 9], cx: f64, cy: f64, c_abs_hi: f64) -> [CBall; 9] {
    let mut p = [CBall::zero(); 9];
    for k in 0..9 {
        p[k] = CBall::pt(a[k], 0.0);
    }
    let mut out = [CBall::zero(); 9];
    for j in 0..9 {
        let mut val = p[8 - j];
        let mut next = [CBall::zero(); 9];
        next[8 - j] = val;
        for k in (0..(8 - j)).rev() {
            val = val.mul_pt(cx, cy, c_abs_hi).add(p[k]);
            next[k] = val;
        }
        out[j] = val;
        for k in 0..(8 - j) {
            p[k] = next[k + 1];
        }
    }
    out
}

const B_POLY_252: [[f64; 9]; 8] = [
    [1260.0, -420.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, -420.0, 210.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 210.0, -126.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, -126.0, 84.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 84.0, -60.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, -60.0, 45.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 45.0, -35.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -35.0, 28.0],
];

/// Rigorous outward-rounded exact-integer directional Taylor lower bound for
/// `252 * 10 * P(zeta_{j+2}) / zeta_{j+2} = sum_{r=0}^7 e_r(w_{-j}) * B_r(1 / w_j)`.
pub fn eval_qj_rigorous(j: usize, boxes: &[PBox; 8]) -> RigLinBound {
    let bj = boxes[j];
    if bj.r0 <= 1e-6 {
        return RigLinBound {
            c0_lo: -1e9,
            c0_mid: 0.0,
            gu: [Iv::pt(0.0); 8],
            gv: [Iv::pt(0.0); 8],
            hi_hi: 1e9,
            hi_k: [0.0; 8],
            lb_252: -1e9,
        };
    }

    let zb = bj.inv();
    let (zcx, zcy) = zb.c;
    let abs_zc_hi = Iv::pt(zcx).sqr().add(Iv::pt(zcy).sqr()).sqrt().hi;

    let mut oc = [(0.0f64, 0.0f64, 0.0f64); 7];
    let mut or = [0.0f64; 7];
    let mut oidx = [0usize; 7];
    let mut p = 0;
    for k in 0..8 {
        if k != j {
            let (kx, ky) = boxes[k].c;
            let k_abs_hi = Iv::pt(kx).sqr().add(Iv::pt(ky).sqr()).sqrt().hi;
            oc[p] = (kx, ky, k_abs_hi);
            or[p] = boxes[k].rad;
            oidx[p] = k;
            p += 1;
        }
    }

    // Compact L1-cache-friendly DP: at step k, active (m, r) pairs have m in 0..sz, r in 0..(8-k).
    // Peak active pairs: max_{k} 2^k * (8 - k) = 128 pairs (27 KB, fits 100% in L1 cache vs 221 KB!).
    // Flat index at step k (width W_k = 8 - k): idx(m, r) = m * W_k + r.
    let mut buf_a = [[CBall::zero(); 9]; 128];
    let mut buf_b = [[CBall::zero(); 9]; 128];
    for r in 0..8 {
        buf_a[r] = shift_poly8_ball(&B_POLY_252[r], zcx, zcy, abs_zc_hi);
    }
    let mut use_a = true;
    let mut sz = 1usize;
    for k in 0..7 {
        let (kx, ky, k_abs_hi) = oc[k];
        let w_cur = 8 - k;
        let w_nxt = 7 - k;
        let (src, dst) = if use_a { (&buf_a, &mut buf_b) } else { (&buf_b, &mut buf_a) };
        for m in 0..sz {
            let base_src = m * w_cur;
            let base_d0 = m * w_nxt;
            let base_d1 = (m | sz) * w_nxt;
            for r in 0..w_nxt {
                let deg_lim = (r + k + 2).min(8);
                let s0 = &src[base_src + r];
                let s1 = &src[base_src + r + 1];
                let i0 = base_d0 + r;
                let i1 = base_d1 + r;
                for d in 0..=deg_lim {
                    let v0 = s0[d];
                    let v1 = s1[d];
                    dst[i0][d] = v0.add(v1.mul_pt(kx, ky, k_abs_hi));
                    dst[i1][d] = v1;
                }
                for d in (deg_lim + 1)..9 {
                    dst[i0][d] = CBall::zero();
                    dst[i1][d] = CBall::zero();
                }
            }
        }
        use_a = !use_a;
        sz <<= 1;
    }
    // After 7 steps (k = 0..7), w_nxt = 1, sz = 128, result is in `res[m][d]` (m in 0..128, d in 0..9)!
    let res = if use_a { &buf_a } else { &buf_b };

    let c0_civ = res[0][0].to_civ();
    let dir_pt = safe_unit_dir(c0_civ);
    let dir = CIv::pt(dir_pt.0, dir_pt.1);
    let c0_lo = dir.mul(c0_civ).re.lo;
    let c0_mid = res[0][0].re.hypot(res[0][0].im) / THRESH_252;

    let mut gu = [Iv::pt(0.0); 8];
    let mut gv = [Iv::pt(0.0); 8];
    let mut lin_other_hi = 0.0f64;
    for k in 0..7 {
        let coeff = res[1 << k][0];
        let bk = boxes[oidx[k]];
        let rot_k = CIv::pt(bk.rot.0, bk.rot.1);
        let c_lin = dir.mul(coeff.to_civ()).mul(rot_k);
        gu[oidx[k]] = c_lin.re;
        gv[oidx[k]] = c_lin.im.neg();
        lin_other_hi = up(
            lin_other_hi + up(up(gu[oidx[k]].abs_max() * bk.hu) + up(gv[oidx[k]].abs_max() * bk.hv)),
        );
    }

    let mut rmask_hi = [1.0f64; 128];
    for m in 1..128usize {
        let lsb = m & (!m + 1);
        let k = lsb.trailing_zeros() as usize;
        rmask_hi[m] = up_pos(rmask_hi[m ^ lsb] * or[k]);
    }
    let mut zrad_pows = [1.0f64; 9];
    for d in 1..9 {
        zrad_pows[d] = up_pos(zrad_pows[d - 1] * zb.rad);
    }
    let mut hi_z_hi = 0.0f64;
    let mut hi_k = [0.0f64; 8];
    for m in 0..128usize {
        let mc = m.count_ones() as usize;
        let rm = rmask_hi[m];
        let d_start = 2usize.saturating_sub(mc);
        for d in d_start..9usize {
            let cb = res[m][d];
            if cb.re == 0.0 && cb.im == 0.0 && cb.err == 0.0 {
                continue;
            }
            // Exact sqrt for degree-2 terms, fast L1 upper bound |re|+|im|+err (>= |z|) for deg >= 3!
            let ah = if mc + d <= 3 {
                cb.abs_hi()
            } else {
                up_pos((cb.re.abs() + cb.im.abs()) + cb.err)
            };
            let term = up_pos(up_pos(ah * rm) * zrad_pows[d]);
            hi_z_hi = up_pos(hi_z_hi + term);
            if d > 0 {
                hi_k[j] += term;
            }
            let mut bits = m;
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                hi_k[oidx[b]] += term;
                bits &= bits - 1;
            }
        }
    }
    hi_z_hi = up(hi_z_hi);

    let coeff_z = res[0][1];
    let c_z_lin = dir.mul(coeff_z.to_civ()).mul(CIv::pt(zb.rot.0, zb.rot.1));
    let lin_z_hi = up(up(c_z_lin.re.abs_max() * zb.hu) + up(c_z_lin.im.abs_max() * zb.hv));
    let lb_standalone = down(down(down(c0_lo - lin_other_hi) - lin_z_hi) - hi_z_hi);

    let cj = CIv::pt(bj.c.0, bj.c.1);
    let inv_cj = CIv::pt(1.0, 0.0).div(cj);
    let inv_cj2 = inv_cj.mul(inv_cj);
    let c_wj = dir
        .mul(coeff_z.to_civ())
        .mul(inv_cj2)
        .scale(-1.0)
        .mul(CIv::pt(bj.rot.0, bj.rot.1));
    gu[j] = c_wj.re;
    gv[j] = c_wj.im.neg();
    let lin_wj_hi = up(up(gu[j].abs_max() * bj.hu) + up(gv[j].abs_max() * bj.hv));

    let shift_z_hi = inv_cj.sub(CIv::pt(zcx, zcy)).abs().hi;
    let abs_cj2_lo = cj.norm_sq().lo;
    let quad_z_hi = up(Iv::pt(bj.rad).sqr().hi / down(abs_cj2_lo * bj.r0));
    let err_z_lin = up(coeff_z.abs_hi() * up(shift_z_hi + quad_z_hi));
    hi_k[j] += err_z_lin;
    let hi_hi = up(hi_z_hi + err_z_lin);
    let lb_w_lin = down(down(down(c0_lo - lin_other_hi) - lin_wj_hi) - hi_hi);

    RigLinBound {
        c0_lo,
        c0_mid,
        gu,
        gv,
        hi_hi,
        hi_k,
        lb_252: lb_standalone.max(lb_w_lin),
    }
}

#[inline]
pub fn combo_lb_rigorous(a: f64, l1: &RigLinBound, l2: &RigLinBound, boxes: &[PBox; 8]) -> f64 {
    let b = 1.0 - a;
    let c0_lo = down(down(b * l1.c0_lo) + down(a * l2.c0_lo));
    let hi_hi = up(up(b * l1.hi_hi) + up(a * l2.hi_hi));
    let mut lin_hi = 0.0f64;
    for k in 0..8 {
        let gu_comb = l1.gu[k].scale(b).add(l2.gu[k].scale(a));
        let gv_comb = l1.gv[k].scale(b).add(l2.gv[k].scale(a));
        let tu = up(gu_comb.abs_max() * boxes[k].hu);
        let tv = up(gv_comb.abs_max() * boxes[k].hv);
        lin_hi = up(lin_hi + up(tu + tv));
    }
    down(down(c0_lo - lin_hi) - hi_hi)
}

pub fn optimal_combo_lb_rigorous(list: &[RigLinBound], boxes: &[PBox; 8]) -> f64 {
    let m = list.len();
    if m < 2 {
        return -1e9;
    }
    let mut w = [0.0f64; 9];
    for i in 0..m {
        w[i] = 1.0 / (m as f64);
    }
    let mut best_w = w;
    let mut best_val = -1e9f64;

    let mut gu_m = [[0.0f64; 8]; 9];
    let mut gv_m = [[0.0f64; 8]; 9];
    for i in 0..m {
        for k in 0..8 {
            gu_m[i][k] = 0.5 * (list[i].gu[k].lo + list[i].gu[k].hi);
            gv_m[i][k] = 0.5 * (list[i].gv[k].lo + list[i].gv[k].hi);
        }
    }

    for iter in 0..16 {
        let mut su = [0.0f64; 8];
        let mut sv = [0.0f64; 8];
        let mut val = 0.0f64;
        for i in 0..m {
            val += w[i] * (list[i].c0_lo - list[i].hi_hi);
        }
        for k in 0..8 {
            let mut guk = 0.0;
            let mut gvk = 0.0;
            for i in 0..m {
                guk += w[i] * gu_m[i][k];
                gvk += w[i] * gv_m[i][k];
            }
            su[k] = if guk >= 0.0 { -1.0 } else { 1.0 };
            sv[k] = if gvk >= 0.0 { -1.0 } else { 1.0 };
            val -= guk.abs() * boxes[k].hu + gvk.abs() * boxes[k].hv;
        }
        if val > best_val {
            best_val = val;
            best_w = w;
        }
        if val > THRESH_252 + 2.0 {
            break;
        }
        let mut g_w = [0.0f64; 9];
        let mut g_max = 0.0f64;
        for i in 0..m {
            let mut gi = list[i].c0_lo - list[i].hi_hi;
            for k in 0..8 {
                gi += su[k] * gu_m[i][k] * boxes[k].hu + sv[k] * gv_m[i][k] * boxes[k].hv;
            }
            g_w[i] = gi;
            g_max = g_max.max(gi.abs());
        }
        if g_max < 1e-12 {
            break;
        }
        let eta = 0.35 / (1.0 + 0.15 * (iter as f64));
        let mut max_e = -1e9f64;
        for i in 0..m {
            g_w[i] = eta * g_w[i] / g_max;
            if g_w[i] > max_e {
                max_e = g_w[i];
            }
        }
        let mut sum_w = 0.0;
        for i in 0..m {
            w[i] *= (g_w[i] - max_e).exp();
            sum_w += w[i];
        }
        for i in 0..m {
            w[i] /= sum_w;
        }
    }

    let mut wi = [0u32; 9];
    let mut sum_i = 0u32;
    let mut max_idx = 0usize;
    for i in 0..m {
        let q = (best_w[i] * 256.0).floor().max(0.0) as u32;
        wi[i] = q;
        sum_i += q;
        if best_w[i] > best_w[max_idx] {
            max_idx = i;
        }
    }
    wi[max_idx] += 256 - sum_i;
    debug_assert_eq!(wi.iter().sum::<u32>(), 256);

    let mut c0_lo = 0.0f64;
    let mut hi_hi = 0.0f64;
    let mut gu_comb = [Iv::pt(0.0); 8];
    let mut gv_comb = [Iv::pt(0.0); 8];
    for i in 0..m {
        if wi[i] == 0 {
            continue;
        }
        let wf = (wi[i] as f64) / 256.0;
        c0_lo = down(c0_lo + down(wf * list[i].c0_lo));
        hi_hi = up(hi_hi + up(wf * list[i].hi_hi));
        for k in 0..8 {
            gu_comb[k] = gu_comb[k].add(list[i].gu[k].scale(wf));
            gv_comb[k] = gv_comb[k].add(list[i].gv[k].scale(wf));
        }
    }
    let mut lin_hi = 0.0f64;
    for k in 0..8 {
        let tu = up(gu_comb[k].abs_max() * boxes[k].hu);
        let tv = up(gv_comb[k].abs_max() * boxes[k].hv);
        lin_hi = up(lin_hi + up(tu + tv));
    }
    down(down(c0_lo - lin_hi) - hi_hi)
}

/// Rigorous centered mean-value-form lower bound on `|252 * 10 * G_10(w)|`.
pub fn eval_g10_252_lb(w: CIv) -> f64 {
    let wc = CIv::pt(0.5 * (w.re.lo + w.re.hi), 0.5 * (w.im.lo + w.im.hi));
    let dw = w.sub(wc);
    let mut g_mid = CIv::pt(G10_252[8], 0.0);
    for k in (0..8).rev() {
        g_mid = g_mid.mul(wc).add(CIv::pt(G10_252[k], 0.0));
    }
    let mut dg = CIv::pt(8.0 * G10_252[8], 0.0);
    for k in (1..8).rev() {
        dg = dg.mul(w).add(CIv::pt((k as f64) * G10_252[k], 0.0));
    }
    g_mid.add(dg.mul(dw)).abs().lo
}

/// Exact integer coefficients of `252 * 10 * H_10^(2)(a, b, v) = A(v) + (a+b) B(v) + a*b C(v)`:
const H10_2_A: [f64; 7] = [1260.0, -2520.0, 3150.0, -2520.0, 1260.0, -360.0, 45.0];
const H10_2_B: [f64; 7] = [-420.0, 1260.0, -1890.0, 1680.0, -900.0, 270.0, -35.0];
const H10_2_C: [f64; 7] = [210.0, -756.0, 1260.0, -1200.0, 675.0, -210.0, 28.0];

pub fn eval_h10_2_polar_lb(ba: PBox, bb: PBox, bv: PBox) -> f64 {
    let a_civ = ba.to_civ();
    let b_civ = bb.to_civ();
    let v_civ = bv.to_civ();
    let ac = CIv::pt(ba.c.0, ba.c.1);
    let bc = CIv::pt(bb.c.0, bb.c.1);
    let vc = CIv::pt(bv.c.0, bv.c.1);

    let eval_p6 = |c: &[f64; 7], z: CIv| -> CIv {
        let mut acc = CIv::pt(c[6], 0.0);
        for k in (0..6).rev() {
            acc = acc.mul(z).add(CIv::pt(c[k], 0.0));
        }
        acc
    };
    let eval_dp6 = |c: &[f64; 7], z: CIv| -> CIv {
        let mut acc = CIv::pt(6.0 * c[6], 0.0);
        for k in (1..6).rev() {
            acc = acc.mul(z).add(CIv::pt((k as f64) * c[k], 0.0));
        }
        acc
    };

    let av_c = eval_p6(&H10_2_A, vc);
    let bv_c = eval_p6(&H10_2_B, vc);
    let cv_c = eval_p6(&H10_2_C, vc);
    let h_mid = av_c.add(ac.add(bc).mul(bv_c)).add(ac.mul(bc).mul(cv_c));

    // Exact directional Taylor at polar centers (ac, bc, vc) with polar-rotated linear terms
    // plus mean-value-form remainder |grad(box) - grad(center)| * rad:
    let dir_pt = safe_unit_dir(h_mid);
    let dir = CIv::pt(dir_pt.0, dir_pt.1);
    let c0_lo = dir.mul(h_mid).re.lo;

    let dha_c = bv_c.add(bc.mul(cv_c));
    let dhb_c = bv_c.add(ac.mul(cv_c));
    let dhv_c = eval_dp6(&H10_2_A, vc)
        .add(ac.add(bc).mul(eval_dp6(&H10_2_B, vc)))
        .add(ac.mul(bc).mul(eval_dp6(&H10_2_C, vc)));

    let lin_a = {
        let g = dir.mul(dha_c).mul(CIv::pt(ba.rot.0, ba.rot.1));
        up(up(g.re.abs_max() * ba.hu) + up(g.im.abs_max() * ba.hv))
    };
    let lin_b = {
        let g = dir.mul(dhb_c).mul(CIv::pt(bb.rot.0, bb.rot.1));
        up(up(g.re.abs_max() * bb.hu) + up(g.im.abs_max() * bb.hv))
    };
    let lin_v = {
        let g = dir.mul(dhv_c).mul(CIv::pt(bv.rot.0, bv.rot.1));
        up(up(g.re.abs_max() * bv.hu) + up(g.im.abs_max() * bv.hv))
    };
    let lin_hi = up(up(lin_a + lin_b) + lin_v);

    let bv_i = eval_p6(&H10_2_B, v_civ);
    let cv_i = eval_p6(&H10_2_C, v_civ);
    let dha_i = bv_i.add(b_civ.mul(cv_i));
    let dhb_i = bv_i.add(a_civ.mul(cv_i));
    let dhv_i = eval_dp6(&H10_2_A, v_civ)
        .add(a_civ.add(b_civ).mul(eval_dp6(&H10_2_B, v_civ)))
        .add(a_civ.mul(b_civ).mul(eval_dp6(&H10_2_C, v_civ)));

    let rem_a = up(dha_i.sub(dha_c).abs().hi * ba.rad);
    let rem_b = up(dhb_i.sub(dhb_c).abs().hi * bb.rad);
    let rem_v = up(dhv_i.sub(dhv_c).abs().hi * bv.rad);
    let rem_hi = up(up(rem_a + rem_b) + rem_v);

    down(down(c0_lo - lin_hi) - rem_hi)
}

/// Rigorous exact-integer mean-value-form lower bound on two-block GWS polynomial at n = 10:
///   F_k(v1, v2) = 252 * 10 * int_0^1 (1-u) (1 - u v1)^k (1 - u v2)^{8-k} du
pub fn eval_twoblock_252_lb(k: usize, v1: CIv, v2: CIv) -> f64 {
    let k2 = 8 - k;
    let c1 = CIv::pt(0.5 * (v1.re.lo + v1.re.hi), 0.5 * (v1.im.lo + v1.im.hi));
    let c2 = CIv::pt(0.5 * (v2.re.lo + v2.re.hi), 0.5 * (v2.im.lo + v2.im.hi));
    let d1 = v1.sub(c1);
    let d2 = v2.sub(c2);

    let mut c1p = [CIv::pt(1.0, 0.0); 9];
    let mut c2p = [CIv::pt(1.0, 0.0); 9];
    let mut v1p = [CIv::pt(1.0, 0.0); 9];
    let mut v2p = [CIv::pt(1.0, 0.0); 9];
    for i in 1..9 {
        c1p[i] = c1p[i - 1].mul(c1);
        c2p[i] = c2p[i - 1].mul(c2);
        v1p[i] = v1p[i - 1].mul(v1);
        v2p[i] = v2p[i - 1].mul(v2);
    }

    let mut f_mid = CIv::zero();
    let mut df_dv1 = CIv::zero();
    let mut df_dv2 = CIv::zero();
    for p in 0..=k {
        for q in 0..=k2 {
            let coef = BINOM[k][p] * BINOM[k2][q] * COEFF_252[p + q];
            f_mid = f_mid.add(c1p[p].mul(c2p[q]).scale(coef));
            if p >= 1 {
                df_dv1 = df_dv1.add(v1p[p - 1].mul(v2p[q]).scale(coef * (p as f64)));
            }
            if q >= 1 {
                df_dv2 = df_dv2.add(v1p[p].mul(v2p[q - 1]).scale(coef * (q as f64)));
            }
        }
    }
    f_mid.add(df_dv1.mul(d1)).add(df_dv2.mul(d2)).abs().lo
}

/// Rigorous 4D outward-rounded lower bound for Stage 1d-1 (Second-Smallest Inversion GWS on Q_2):
///   `F(b, rho, u) = (b * V_0(u) - V_1(u)) - rho * (b * V_1(u) - V_2(u))`
/// where `|rho| <= 1`, `b in b_civ`, `u = b * z in u_civ`, and
///   `V_s(u) = sum_{q=0}^6 binom(6, q) * (-1)^s * COEFF_252[q + s] * u^{6 - q}` (s = 0, 1, 2).
/// Lower bound over all `|rho| <= 1`: `|b * V_0(u) - V_1(u)| - |b * V_1(u) - V_2(u)|`!
pub fn eval_inv_gws_q2_lb(b_civ: CIv, u_civ: CIv) -> f64 {
    // Ascending powers of u (u^k corresponds to q = 6 - k):
    // V_0: [C[6]*1, C[5]*6, C[4]*15, C[3]*20, C[2]*15, C[1]*6, C[0]*1]
    const V0: [f64; 7] = [45.0, -360.0, 1260.0, -2520.0, 3150.0, -2520.0, 1260.0];
    // V_1: -1 * [C[7]*1, C[6]*6, C[5]*15, C[4]*20, C[3]*15, C[2]*6, C[1]*1]
    const V1: [f64; 7] = [35.0, -270.0, 900.0, -1680.0, 1890.0, -1260.0, 420.0];
    // V_2: [C[8]*1, C[7]*6, C[6]*15, C[5]*20, C[4]*15, C[3]*6, C[2]*1]
    const V2: [f64; 7] = [28.0, -210.0, 675.0, -1200.0, 1260.0, -756.0, 210.0];

    let bc = CIv::pt(0.5 * (b_civ.re.lo + b_civ.re.hi), 0.5 * (b_civ.im.lo + b_civ.im.hi));
    let uc = CIv::pt(0.5 * (u_civ.re.lo + u_civ.re.hi), 0.5 * (u_civ.im.lo + u_civ.im.hi));
    let db = b_civ.sub(bc);
    let du = u_civ.sub(uc);

    let eval_p6 = |c: &[f64; 7], z: CIv| -> CIv {
        let mut acc = CIv::pt(c[6], 0.0);
        for k in (0..6).rev() {
            acc = acc.mul(z).add(CIv::pt(c[k], 0.0));
        }
        acc
    };
    let eval_dp6 = |c: &[f64; 7], z: CIv| -> CIv {
        let mut acc = CIv::pt(6.0 * c[6], 0.0);
        for k in (1..6).rev() {
            acc = acc.mul(z).add(CIv::pt((k as f64) * c[k], 0.0));
        }
        acc
    };

    // Centered mean-value form for A(b, u) = b*V_0(u) - V_1(u) and B(b, u) = b*V_1(u) - V_2(u):
    let a_mid = bc.mul(eval_p6(&V0, uc)).sub(eval_p6(&V1, uc));
    let da_db = eval_p6(&V0, u_civ);
    let da_du = b_civ.mul(eval_dp6(&V0, u_civ)).sub(eval_dp6(&V1, u_civ));
    let a_mvf = a_mid.add(da_db.mul(db)).add(da_du.mul(du));

    let b_mid = bc.mul(eval_p6(&V1, uc)).sub(eval_p6(&V2, uc));
    let db_db = eval_p6(&V1, u_civ);
    let db_du = b_civ.mul(eval_dp6(&V1, u_civ)).sub(eval_dp6(&V2, u_civ));
    let b_mvf = b_mid.add(db_db.mul(db)).add(db_du.mul(du));

    down(a_mvf.abs().lo - b_mvf.abs().hi)
}

/// Rigorous centered mean-value-form lower bound on `|252 * 10 * Q_diag(a, u)|` where
///   `252 * 10 * Q_diag(a, u) = sum_{r=0}^7 binom(7, r) * (COEFF_252[r] + COEFF_252[r+1] * x) * u^r`
/// with `x = 1 / a` (i.e. `P(zeta_a) / zeta_a` when all 7 other points collapse via GWS to `v = a * u`).
pub fn eval_qdiag_252_lb(x_civ: CIv, u_civ: CIv) -> f64 {
    // P_0(u) = sum_{r=0}^7 binom(7, r) * COEFF_252[r] * u^r
    // P_1(u) = sum_{r=0}^7 binom(7, r) * COEFF_252[r+1] * u^r
    const P0: [f64; 8] = [1260.0, -2940.0, 4410.0, -4410.0, 2940.0, -1260.0, 315.0, -35.0];
    const P1: [f64; 8] = [-420.0, 1470.0, -2646.0, 2940.0, -2100.0, 945.0, -245.0, 28.0];

    let xc = CIv::pt(0.5 * (x_civ.re.lo + x_civ.re.hi), 0.5 * (x_civ.im.lo + x_civ.im.hi));
    let uc = CIv::pt(0.5 * (u_civ.re.lo + u_civ.re.hi), 0.5 * (u_civ.im.lo + u_civ.im.hi));
    let dx = x_civ.sub(xc);
    let du = u_civ.sub(uc);

    let eval_p7 = |c: &[f64; 8], z: CIv| -> CIv {
        let mut acc = CIv::pt(c[7], 0.0);
        for k in (0..7).rev() {
            acc = acc.mul(z).add(CIv::pt(c[k], 0.0));
        }
        acc
    };
    let eval_dp7 = |c: &[f64; 8], z: CIv| -> CIv {
        let mut acc = CIv::pt(7.0 * c[7], 0.0);
        for k in (1..7).rev() {
            acc = acc.mul(z).add(CIv::pt((k as f64) * c[k], 0.0));
        }
        acc
    };

    let f_mid = eval_p7(&P0, uc).add(xc.mul(eval_p7(&P1, uc)));
    let df_dx = eval_p7(&P1, u_civ);
    let df_du = eval_dp7(&P0, u_civ).add(x_civ.mul(eval_dp7(&P1, u_civ)));
    f_mid.add(df_dx.mul(dx)).add(df_du.mul(du)).abs().lo
}
