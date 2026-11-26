//! Rigorous outward-rounded IEEE-754 interval arithmetic (`Iv`) and complex intervals (`CIv`).
//!
//! Uses `f64::next_down()` / `f64::next_up()` (IEEE-754 strict outward rounding) on every
//! arithmetic operation, and conservative 4-ULP outward widening on `sin`/`cos`, ensuring
//! deterministic mathematical soundness across x86_64 and aarch64 without relying on CPU
//! floating-point rounding-mode registers (which LLVM can reorder).

use std::f64::consts::{FRAC_PI_2, PI};

#[inline]
pub fn down(x: f64) -> f64 {
    if x.is_nan() { f64::NEG_INFINITY } else { x.next_down() }
}

#[inline]
pub fn up(x: f64) -> f64 {
    if x.is_nan() { f64::INFINITY } else { x.next_up() }
}

#[inline]
pub fn down4(x: f64) -> f64 {
    down(down(down(down(x))))
}

#[inline]
pub fn up4(x: f64) -> f64 {
    up(up(up(up(x))))
}

/// Closed real interval `[lo, hi]` with `lo <= hi`.
#[derive(Clone, Copy, Debug)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}

impl Iv {
    #[inline]
    pub const fn pt(x: f64) -> Self {
        Iv { lo: x, hi: x }
    }

    #[inline]
    pub fn new(lo: f64, hi: f64) -> Self {
        debug_assert!(lo <= hi, "Iv::new invalid: [{}, {}]", lo, hi);
        Iv { lo, hi }
    }

    #[inline]
    pub fn add(self, o: Iv) -> Iv {
        Iv { lo: down(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }

    #[inline]
    pub fn sub(self, o: Iv) -> Iv {
        Iv { lo: down(self.lo - o.hi), hi: up(self.hi - o.lo) }
    }

    #[inline]
    pub fn neg(self) -> Iv {
        Iv { lo: -self.hi, hi: -self.lo }
    }

    #[inline]
    pub fn mul(self, o: Iv) -> Iv {
        let p1 = self.lo * o.lo;
        let p2 = self.lo * o.hi;
        let p3 = self.hi * o.lo;
        let p4 = self.hi * o.hi;
        let lo = p1.min(p2).min(p3).min(p4);
        let hi = p1.max(p2).max(p3).max(p4);
        Iv { lo: down(lo), hi: up(hi) }
    }

    #[inline]
    pub fn scale(self, s: f64) -> Iv {
        if s >= 0.0 {
            Iv { lo: down(self.lo * s), hi: up(self.hi * s) }
        } else {
            Iv { lo: down(self.hi * s), hi: up(self.lo * s) }
        }
    }

    #[inline]
    pub fn div(self, o: Iv) -> Iv {
        assert!(o.lo > 0.0 || o.hi < 0.0, "Iv::div by interval containing 0");
        let inv = Iv { lo: down(1.0 / o.hi), hi: up(1.0 / o.lo) };
        self.mul(inv)
    }

    #[inline]
    pub fn sqr(self) -> Iv {
        if self.lo >= 0.0 {
            Iv { lo: down(self.lo * self.lo), hi: up(self.hi * self.hi) }
        } else if self.hi <= 0.0 {
            Iv { lo: down(self.hi * self.hi), hi: up(self.lo * self.lo) }
        } else {
            let m = self.lo.abs().max(self.hi.abs());
            Iv { lo: 0.0, hi: up(m * m) }
        }
    }

    #[inline]
    pub fn sqrt(self) -> Iv {
        let lo = if self.lo <= 0.0 { 0.0 } else { down(self.lo.sqrt()) };
        let hi = if self.hi <= 0.0 { 0.0 } else { up(self.hi.sqrt()) };
        Iv { lo, hi }
    }

    #[inline]
    pub fn abs_max(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }

    #[allow(dead_code)]
    #[inline]
    pub fn abs_min(self) -> f64 {
        if self.lo > 0.0 {
            self.lo
        } else if self.hi < 0.0 {
            -self.hi
        } else {
            0.0
        }
    }

    #[inline]
    pub fn powi_nonneg(self, n: usize) -> Iv {
        // Exact monotonic power for self.lo >= 0
        debug_assert!(self.lo >= 0.0);
        let mut r = Iv::pt(1.0);
        for _ in 0..n {
            r = r.mul(self);
        }
        r
    }

    /// Outward-rounded enclosure of `cos(t)` for `t in [-PI, PI]` (or any interval).
    pub fn cos(self) -> Iv {
        if self.hi - self.lo >= 2.0 * PI {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        // Shift into [0, 2*PI) using exact k = floor(lo / (2*PI))
        let two_pi = 2.0 * PI;
        let k = (self.lo / two_pi).floor();
        let a = self.lo - k * two_pi;
        let b = self.hi - k * two_pi;
        let c1 = down4(self.lo.cos());
        let c2 = down4(self.hi.cos());
        let u1 = up4(self.lo.cos());
        let u2 = up4(self.hi.cos());
        let mut lo = c1.min(c2);
        let mut hi = u1.max(u2);
        // Local minima of cos at PI, 3*PI (allow 1e-12 slack on boundary comparison)
        if (a <= PI + 1e-12 && b >= PI - 1e-12) || (a <= 3.0 * PI + 1e-12 && b >= 3.0 * PI - 1e-12) {
            lo = -1.0;
        }
        // Local maxima of cos at 0, 2*PI, 4*PI
        if (a <= 1e-12 && b >= -1e-12)
            || (a <= two_pi + 1e-12 && b >= two_pi - 1e-12)
            || (a <= 4.0 * PI + 1e-12 && b >= 4.0 * PI - 1e-12)
        {
            hi = 1.0;
        }
        Iv { lo: lo.max(-1.0), hi: hi.min(1.0) }
    }

    /// Outward-rounded enclosure of `sin(t)`.
    pub fn sin(self) -> Iv {
        // sin(t) = cos(t - pi/2)
        let pi2 = Iv { lo: down(FRAC_PI_2), hi: up(FRAC_PI_2) };
        self.sub(pi2).cos()
    }
}

/// Complex interval `re + i * im`.
#[derive(Clone, Copy, Debug)]
pub struct CIv {
    pub re: Iv,
    pub im: Iv,
}

impl CIv {
    #[inline]
    pub const fn pt(re: f64, im: f64) -> Self {
        CIv { re: Iv::pt(re), im: Iv::pt(im) }
    }

    #[inline]
    pub const fn zero() -> Self {
        CIv::pt(0.0, 0.0)
    }

    #[inline]
    pub fn add(self, o: CIv) -> CIv {
        CIv { re: self.re.add(o.re), im: self.im.add(o.im) }
    }

    #[inline]
    pub fn sub(self, o: CIv) -> CIv {
        CIv { re: self.re.sub(o.re), im: self.im.sub(o.im) }
    }

    #[inline]
    pub fn mul(self, o: CIv) -> CIv {
        let ac = self.re.mul(o.re);
        let bd = self.im.mul(o.im);
        let ad = self.re.mul(o.im);
        let bc = self.im.mul(o.re);
        CIv { re: ac.sub(bd), im: ad.add(bc) }
    }

    #[inline]
    pub fn scale(self, s: f64) -> CIv {
        CIv { re: self.re.scale(s), im: self.im.scale(s) }
    }

    #[inline]
    pub fn conj(self) -> CIv {
        CIv { re: self.re, im: self.im.neg() }
    }

    #[inline]
    pub fn norm_sq(self) -> Iv {
        self.re.sqr().add(self.im.sqr())
    }

    #[inline]
    pub fn abs(self) -> Iv {
        self.norm_sq().sqrt()
    }

    #[inline]
    pub fn div(self, o: CIv) -> CIv {
        let d = o.norm_sq();
        assert!(d.lo > 0.0, "CIv::div by interval containing 0");
        let num = self.mul(o.conj());
        CIv { re: num.re.div(d), im: num.im.div(d) }
    }
}

/// Rigorous polar box `r in [r0, r1], theta in [t0, t1]` with outward-rounded
/// rotated-rectangle enclosure:
///   for EVERY `w = r * e^{i theta}` in the polar box,
///   `w = c + rot * (du + i * dv)` with `|du| <= hu`, `|dv| <= hv`, `|w - c| <= rad`.
/// Here `c` and `rot` are EXACT `f64` complex points (zero center rounding!),
/// and `hu`, `hv`, `rad` are RIGOROUSLY COMPUTED upper bounds via outward-rounded `Iv`!
#[derive(Clone, Copy, Debug)]
pub struct PBox {
    pub r0: f64,
    pub r1: f64,
    pub t0: f64,
    pub t1: f64,
    pub rot: (f64, f64), // exact f64 unit-approx vector (rx, ry)
    pub c: (f64, f64),   // exact f64 center (cx, cy)
    pub hu: f64,         // rigorous upper bound on |du|
    pub hv: f64,         // rigorous upper bound on |dv|
    pub rad: f64,        // rigorous upper bound on |w - c| = |rot| * hypot(hu, hv)
}

impl PBox {
    pub fn new(r0: f64, r1: f64, t0: f64, t1: f64) -> Self {
        debug_assert!(0.0 <= r0 && r0 <= r1);
        debug_assert!(t0 <= t1);
        let tm = 0.5 * (t0 + t1);
        let rx = tm.cos();
        let ry = tm.sin();
        let rot = (rx, ry);

        // Exact outward-rounded enclosure of angle offset delta = theta - tm:
        // delta in [t0 - tm, t1 - tm]
        let dt_iv = Iv { lo: down(t0 - tm), hi: up(t1 - tm) };
        let cos_d = dt_iv.cos();
        let sin_d = dt_iv.sin();
        let r_iv = Iv::new(r0, r1);

        // Note: e^{i theta} = e^{i tm} * (cos_d + i sin_d).
        // Let e_tm = (cos_iv(tm), sin_iv(tm)).
        // Compare e_tm against our exact f64 `rot = (rx, ry)`:
        //   e_tm / rot = (e_tm * conj(rot)) / |rot|^2 = (1 + eps_u, eps_v)!
        let e_tm = CIv { re: Iv::pt(tm).cos(), im: Iv::pt(tm).sin() };
        let rot_iv = CIv::pt(rx, ry);
        let ratio = e_tm.div(rot_iv); // encloses e^{i tm} / rot tightly around (1, 0)

        // Therefore, w / rot = r * (cos_d + i sin_d) * (e^{i tm} / rot):
        let w_over_rot = CIv { re: r_iv.mul(cos_d), im: r_iv.mul(sin_d) }.mul(ratio);

        // Pick exact f64 midpoint uc of w_over_rot.re, and set exact c = (rx * uc, ry * uc)
        let uc = 0.5 * (w_over_rot.re.lo + w_over_rot.re.hi);
        let c = (rx * uc, ry * uc);

        // Now (w - c) / rot = w / rot - c / rot!
        let c_over_rot = CIv::pt(c.0, c.1).div(rot_iv);
        let diff_rot = w_over_rot.sub(c_over_rot);

        let hu = diff_rot.re.abs_max();
        let hv = diff_rot.im.abs_max();
        // |w - c| = |rot| * |(w - c) / rot| <= |rot|_hi * sqrt(hu^2 + hv^2)_hi
        let rot_abs_hi = rot_iv.abs().hi;
        let duv_rad = Iv::pt(hu).sqr().add(Iv::pt(hv).sqr()).sqrt().hi;
        let rad = up(rot_abs_hi * duv_rad);

        PBox { r0, r1, t0, t1, rot, c, hu, hv, rad }
    }

    #[inline]
    pub fn same(&self, o: &PBox) -> bool {
        self.r0 == o.r0 && self.r1 == o.r1 && self.t0 == o.t0 && self.t1 == o.t1
    }

    /// Outward-rounded Cartesian bounding box `CIv` enclosing this polar box.
    pub fn to_civ(&self) -> CIv {
        // w = c + rot * ([-hu, hu] + i [-hv, hv])
        let du = Iv { lo: -self.hu, hi: self.hu };
        let dv = Iv { lo: -self.hv, hi: self.hv };
        CIv::pt(self.c.0, self.c.1).add(CIv::pt(self.rot.0, self.rot.1).mul(CIv { re: du, im: dv }))
    }

    /// Conjugate polar box (mirror across real axis: theta -> -theta).
    pub fn conj(&self) -> PBox {
        PBox::new(self.r0, self.r1, -self.t1, -self.t0)
    }

    /// Rigorous outward-rounded reciprocal polar box enclosing `z = 1/w` for all `w in self`.
    pub fn inv(&self) -> PBox {
        assert!(self.r0 > 0.0, "PBox::inv called with r0 <= 0");
        let zr0 = down(1.0 / self.r1).max(0.0);
        let zr1 = up(1.0 / self.r0);
        PBox::new(zr0, zr1, -self.t1, -self.t0)
    }
}
