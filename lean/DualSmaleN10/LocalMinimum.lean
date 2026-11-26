/-
  DualSmaleN10/LocalMinimum.lean

  1. Universal Second-Order Strict Positivity Theorem for ALL degrees n >= 3.
  2. Stage 0 Quantitative Local Ball Theorem for `H_10^(2)(a, b, v)` at radius `DELTA_LOCAL = 1/10`:
     For ALL `(a, b, v)` in the closed unit polydisk `D^3 \ {(1, 1, 1)}` with
       `max(‖a - 1‖, ‖b - 1‖, ‖v - 1‖) <= 1 / 10`,
     we have STRICTLY:
       `1 < ‖10 * H_10^(2)(a, b, v)‖`.
     Uses the exact `O(delta^2 * X)` cross-term & degree-3 real-part bound (zero `O(delta * S)` loss)
     and the exact sum-of-squares decomposition
       `324 * (Q_y - (5/324)*(ya^2 + yb^2 + 6*yv^2)) = 15*(ya + yb - 2*yv)^2 + 20*(ya - yb)^2 >= 0`.
-/

import DualSmaleN10.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmaleN10

/-- **Universal Second-Order Strict Positivity Theorem (ALL degrees `n ≥ 3`)**. -/
theorem universal_local_quadratic_lower_bound {n : ℕ} (hn : 3 ≤ n)
    (x y : Fin (n - 2) → ℝ)
    (hdisk : ∀ k, 2 * x k + (x k) ^ 2 + (y k) ^ 2 ≤ 0) :
    (2 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) -
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ) ^ 2) * (∑ k, y k) ^ 2
    ≥ ((n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (x k) ^ 2) := by
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hx_sum : ∑ k, ((x k) ^ 2 + (y k) ^ 2) / 2 ≤ ∑ k, (-x k) := by
    apply Finset.sum_le_sum
    intro k _
    linarith [hdisk k]
  have hcs : (∑ k : Fin (n - 2), y k) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * ∑ k : Fin (n - 2), (y k) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (y i - y j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (y i - y j) ^ 2 =
        2 * (((n - 2 : ℕ) : ℝ) * ∑ k : Fin (n - 2), (y k) ^ 2 - (∑ k : Fin (n - 2), y k) ^ 2) := by
      have h2 : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), 2 * y i * y j = 2 * (∑ i : Fin (n - 2), y i) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
      ring
    linarith
  set Sx2 : ℝ := ∑ k, (x k) ^ 2
  set Sy2 : ℝ := ∑ k, (y k) ^ 2
  set Sy : ℝ := ∑ k, y k
  set m1 : ℝ := ((n - 1 : ℕ) : ℝ)
  set m2 : ℝ := ((n - 2 : ℕ) : ℝ)
  have hn_cast : (n : ℝ) = m1 + 1 := by
    dsimp [m1]; exact_mod_cast (show n = (n - 1) + 1 by omega)
  have hm1_m2 : m1 = m2 + 1 := by
    dsimp [m1, m2]; exact_mod_cast (show n - 1 = (n - 2) + 1 by omega)
  have hsum_split : ∑ k, ((x k) ^ 2 + (y k) ^ 2) / 2 = (Sx2 + Sy2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsum_split] at hx_sum
  have hstep1 : (2 / m1) * ((Sx2 + Sy2) / 2) ≤ (2 / m1) * (∑ k, (-x k)) := by
    exact mul_le_mul_of_nonneg_left hx_sum (div_nonneg (by norm_num) (le_of_lt h1_pos))
  have hden : 0 < m1 ^ 2 * m2 := mul_pos (sq_pos_of_pos h1_pos) h2_pos
  have hkey : (2 / m1) * ((Sx2 + Sy2) / 2) - (2 / (m1 * m2)) * (Sy ^ 2 - Sy2) + (1 / m1 ^ 2) * Sy ^ 2
      - ((n : ℝ) / (m1 ^ 2 * m2)) * Sy2 - (1 / m1) * Sx2 =
      ((m1 + 1) / (m1 ^ 2 * m2)) * (m2 * Sy2 - Sy ^ 2) := by
    rw [hn_cast, hm1_m2]
    field_simp [ne_of_gt h1_pos, ne_of_gt h2_pos]
    ring
  have hnonneg : 0 ≤ ((m1 + 1) / (m1 ^ 2 * m2)) * (m2 * Sy2 - Sy ^ 2) := by
    apply mul_nonneg
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · linarith [hcs]
  linarith

/-- Key `O(δ² X)` real-part bound for any triple product `z1 * z2 * z3` with `z_k.re ≥ 0`
    and `‖z_k‖ ≤ δ`: `|(z1 * z2 * z3).re| ≤ (z1.re + z2.re + z3.re) * δ²`. -/
private lemma abs_re_mul3_le {z1 z2 z3 : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hx1 : 0 ≤ z1.re) (hx2 : 0 ≤ z2.re) (hx3 : 0 ≤ z3.re)
    (h1 : ‖z1‖ ≤ δ) (h2 : ‖z2‖ ≤ δ) (h3 : ‖z3‖ ≤ δ) :
    |(z1 * z2 * z3).re| ≤ (z1.re + z2.re + z3.re) * δ ^ 2 := by
  have hid : (z1 * z2 * z3).re =
      z1.re * (z2 * z3).re - z2.re * (z1.im * z3.im) - z3.re * (z1.im * z2.im) := by
    simp only [Complex.mul_re, Complex.mul_im]
    ring
  rw [hid]
  have h23 : |(z2 * z3).re| ≤ δ ^ 2 := by
    calc |(z2 * z3).re| ≤ ‖z2 * z3‖ := Complex.abs_re_le_norm _
      _ = ‖z2‖ * ‖z3‖ := norm_mul _ _
      _ ≤ δ * δ := mul_le_mul h2 h3 (norm_nonneg _) hδ
      _ = δ ^ 2 := by ring
  have hy1 : |z1.im| ≤ δ := le_trans (Complex.abs_im_le_norm z1) h1
  have hy2 : |z2.im| ≤ δ := le_trans (Complex.abs_im_le_norm z2) h2
  have hy3 : |z3.im| ≤ δ := le_trans (Complex.abs_im_le_norm z3) h3
  have h13 : |z1.im * z3.im| ≤ δ ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg z1.im, abs_nonneg z3.im]
  have h12 : |z1.im * z2.im| ≤ δ ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg z1.im, abs_nonneg z2.im]
  have ht1 : |z1.re * (z2 * z3).re - z2.re * (z1.im * z3.im) - z3.re * (z1.im * z2.im)| ≤
      |z1.re * (z2 * z3).re| + |z2.re * (z1.im * z3.im)| + |z3.re * (z1.im * z2.im)| := by
    calc _ ≤ |z1.re * (z2 * z3).re - z2.re * (z1.im * z3.im)| + |z3.re * (z1.im * z2.im)| := abs_sub _ _
      _ ≤ (|z1.re * (z2 * z3).re| + |z2.re * (z1.im * z3.im)|) + |z3.re * (z1.im * z2.im)| := by
            linarith [abs_sub (z1.re * (z2 * z3).re) (z2.re * (z1.im * z3.im))]
      _ = _ := by ring
  simp only [abs_mul, abs_of_nonneg hx1, abs_of_nonneg hx2, abs_of_nonneg hx3] at ht1
  have h13' : |z1.im| * |z3.im| ≤ δ ^ 2 := by simpa [abs_mul] using h13
  have h12' : |z1.im| * |z2.im| ≤ δ ^ 2 := by simpa [abs_mul] using h12
  nlinarith

private lemma norm_add_le_of_le {a b : ℂ} {ra rb : ℝ} (ha : ‖a‖ ≤ ra) (hb : ‖b‖ ≤ rb) :
    ‖a + b‖ ≤ ra + rb :=
  le_trans (norm_add_le a b) (add_le_add ha hb)

private lemma h10_2_r4_bound {da db dv : ℂ}
    (hda : ‖da‖ ≤ 1 / 10) (hdb : ‖db‖ ≤ 1 / 10) (hdv : ‖dv‖ ≤ 1 / 10) :
    ‖(5 / 42 : ℂ) * dv ^ 4 + (10 / 63 : ℂ) * da * dv ^ 3 + (10 / 63 : ℂ) * db * dv ^ 3 +
      (5 / 42 : ℂ) * da * db * dv ^ 2 + (1 / 21 : ℂ) * dv ^ 5 + (5 / 42 : ℂ) * da * dv ^ 4 +
      (5 / 42 : ℂ) * db * dv ^ 4 + (10 / 63 : ℂ) * da * db * dv ^ 3 + (1 / 84 : ℂ) * dv ^ 6 +
      (1 / 14 : ℂ) * da * dv ^ 5 + (1 / 14 : ℂ) * db * dv ^ 5 + (5 / 28 : ℂ) * da * db * dv ^ 4 +
      (1 / 36 : ℂ) * da * dv ^ 6 + (1 / 36 : ℂ) * db * dv ^ 6 + (1 / 6 : ℂ) * da * db * dv ^ 5 +
      (1 / 9 : ℂ) * da * db * dv ^ 6‖ ≤ (1 / 150 : ℝ) * ‖dv‖ ^ 2 := by
  have hsum :
      ‖(5 / 42 : ℂ) * dv ^ 4 + (10 / 63 : ℂ) * da * dv ^ 3 + (10 / 63 : ℂ) * db * dv ^ 3 +
        (5 / 42 : ℂ) * da * db * dv ^ 2 + (1 / 21 : ℂ) * dv ^ 5 + (5 / 42 : ℂ) * da * dv ^ 4 +
        (5 / 42 : ℂ) * db * dv ^ 4 + (10 / 63 : ℂ) * da * db * dv ^ 3 + (1 / 84 : ℂ) * dv ^ 6 +
        (1 / 14 : ℂ) * da * dv ^ 5 + (1 / 14 : ℂ) * db * dv ^ 5 + (5 / 28 : ℂ) * da * db * dv ^ 4 +
        (1 / 36 : ℂ) * da * dv ^ 6 + (1 / 36 : ℂ) * db * dv ^ 6 + (1 / 6 : ℂ) * da * db * dv ^ 5 +
        (1 / 9 : ℂ) * da * db * dv ^ 6‖ ≤
      (5 / 42) * ‖dv‖ ^ 4 + (10 / 63) * ‖da‖ * ‖dv‖ ^ 3 + (10 / 63) * ‖db‖ * ‖dv‖ ^ 3 +
      (5 / 42) * ‖da‖ * ‖db‖ * ‖dv‖ ^ 2 + (1 / 21) * ‖dv‖ ^ 5 + (5 / 42) * ‖da‖ * ‖dv‖ ^ 4 +
      (5 / 42) * ‖db‖ * ‖dv‖ ^ 4 + (10 / 63) * ‖da‖ * ‖db‖ * ‖dv‖ ^ 3 + (1 / 84) * ‖dv‖ ^ 6 +
      (1 / 14) * ‖da‖ * ‖dv‖ ^ 5 + (1 / 14) * ‖db‖ * ‖dv‖ ^ 5 + (5 / 28) * ‖da‖ * ‖db‖ * ‖dv‖ ^ 4 +
      (1 / 36) * ‖da‖ * ‖dv‖ ^ 6 + (1 / 36) * ‖db‖ * ‖dv‖ ^ 6 + (1 / 6) * ‖da‖ * ‖db‖ * ‖dv‖ ^ 5 +
      (1 / 9) * ‖da‖ * ‖db‖ * ‖dv‖ ^ 6 := by
    refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
        ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      (simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, norm_one]; exact le_rfl)
  set ra : ℝ := ‖da‖; set rb : ℝ := ‖db‖; set rv : ℝ := ‖dv‖
  have hra : 0 ≤ ra ∧ ra ≤ 1 / 10 := ⟨norm_nonneg da, hda⟩
  have hrb : 0 ≤ rb ∧ rb ≤ 1 / 10 := ⟨norm_nonneg db, hdb⟩
  have hrv : 0 ≤ rv ∧ rv ≤ 1 / 10 := ⟨norm_nonneg dv, hdv⟩
  have hrv2 : 0 ≤ rv ^ 2 := sq_nonneg rv
  have h3 : rv ^ 3 ≤ (1 / 10) * rv ^ 2 := by nlinarith only [hrv.1, hrv.2, hrv2]
  have h4 : rv ^ 4 ≤ (1 / 100) * rv ^ 2 := by nlinarith only [hrv.1, hrv.2, h3]
  have h5 : rv ^ 5 ≤ (1 / 1000) * rv ^ 2 := by nlinarith only [hrv.1, hrv.2, h4]
  have h6 : rv ^ 6 ≤ (1 / 10000) * rv ^ 2 := by nlinarith only [hrv.1, hrv.2, h5]
  have hab : ra * rb ≤ 1 / 100 := by nlinarith only [hra.1, hra.2, hrb.1, hrb.2]
  have ha3 : ra * rv ^ 3 ≤ (1 / 100) * rv ^ 2 := by nlinarith only [hra.1, hra.2, h3, hrv.1]
  have hb3 : rb * rv ^ 3 ≤ (1 / 100) * rv ^ 2 := by nlinarith only [hrb.1, hrb.2, h3, hrv.1]
  have hab2 : ra * rb * rv ^ 2 ≤ (1 / 100) * rv ^ 2 := by nlinarith only [hab, hrv2]
  have ha4 : ra * rv ^ 4 ≤ (1 / 1000) * rv ^ 2 := by nlinarith only [hra.1, hra.2, h4, hrv.1]
  have hb4 : rb * rv ^ 4 ≤ (1 / 1000) * rv ^ 2 := by nlinarith only [hrb.1, hrb.2, h4, hrv.1]
  have hab3 : ra * rb * rv ^ 3 ≤ (1 / 1000) * rv ^ 2 := by
    calc ra * rb * rv ^ 3 ≤ (1 / 100) * ((1 / 10) * rv ^ 2) :=
          mul_le_mul hab h3 (pow_nonneg hrv.1 3) (by norm_num)
      _ = (1 / 1000) * rv ^ 2 := by ring
  have ha5 : ra * rv ^ 5 ≤ (1 / 10000) * rv ^ 2 := by nlinarith only [hra.1, hra.2, h5, hrv.1]
  have hb5 : rb * rv ^ 5 ≤ (1 / 10000) * rv ^ 2 := by nlinarith only [hrb.1, hrb.2, h5, hrv.1]
  have hab4 : ra * rb * rv ^ 4 ≤ (1 / 10000) * rv ^ 2 := by
    calc ra * rb * rv ^ 4 ≤ (1 / 100) * ((1 / 100) * rv ^ 2) :=
          mul_le_mul hab h4 (pow_nonneg hrv.1 4) (by norm_num)
      _ = (1 / 10000) * rv ^ 2 := by ring
  have ha6 : ra * rv ^ 6 ≤ (1 / 100000) * rv ^ 2 := by nlinarith only [hra.1, hra.2, h6, hrv.1]
  have hb6 : rb * rv ^ 6 ≤ (1 / 100000) * rv ^ 2 := by nlinarith only [hrb.1, hrb.2, h6, hrv.1]
  have hab5 : ra * rb * rv ^ 5 ≤ (1 / 100000) * rv ^ 2 := by
    calc ra * rb * rv ^ 5 ≤ (1 / 100) * ((1 / 1000) * rv ^ 2) :=
          mul_le_mul hab h5 (pow_nonneg hrv.1 5) (by norm_num)
      _ = (1 / 100000) * rv ^ 2 := by ring
  have hab6 : ra * rb * rv ^ 6 ≤ (1 / 1000000) * rv ^ 2 := by
    calc ra * rb * rv ^ 6 ≤ (1 / 100) * ((1 / 10000) * rv ^ 2) :=
          mul_le_mul hab h6 (pow_nonneg hrv.1 6) (by norm_num)
      _ = (1 / 1000000) * rv ^ 2 := by ring
  linarith only [hsum, h4, h5, h6, ha3, hb3, hab2, ha4, hb4, hab3, ha5, hb5, hab4, ha6, hb6, hab5, hab6, hrv2]

private lemma h10_2_taylor_decomp (a b v : ℂ) :
    (10 : ℂ) * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v))) =
      (1 + ((1 / 9 : ℂ) * (1 - a) + (1 / 9 : ℂ) * (1 - b) + (2 / 3 : ℂ) * (1 - v)) +
        ((1 / 36 : ℂ) * (1 - a) * (1 - b) + (1 / 6 : ℂ) * (1 - a) * (1 - v) +
          (1 / 6 : ℂ) * (1 - b) * (1 - v) + (5 / 12 : ℂ) * (1 - v) ^ 2) +
        ((1 / 14 : ℂ) * (1 - a) * (1 - b) * (1 - v) + (5 / 28 : ℂ) * (1 - a) * (1 - v) ^ 2 +
          (5 / 28 : ℂ) * (1 - b) * (1 - v) ^ 2 + (5 / 21 : ℂ) * (1 - v) ^ 3)) +
      ((5 / 42 : ℂ) * (1 - v) ^ 4 + (10 / 63 : ℂ) * (1 - a) * (1 - v) ^ 3 +
        (10 / 63 : ℂ) * (1 - b) * (1 - v) ^ 3 + (5 / 42 : ℂ) * (1 - a) * (1 - b) * (1 - v) ^ 2 +
        (1 / 21 : ℂ) * (1 - v) ^ 5 + (5 / 42 : ℂ) * (1 - a) * (1 - v) ^ 4 +
        (5 / 42 : ℂ) * (1 - b) * (1 - v) ^ 4 + (10 / 63 : ℂ) * (1 - a) * (1 - b) * (1 - v) ^ 3 +
        (1 / 84 : ℂ) * (1 - v) ^ 6 + (1 / 14 : ℂ) * (1 - a) * (1 - v) ^ 5 +
        (1 / 14 : ℂ) * (1 - b) * (1 - v) ^ 5 + (5 / 28 : ℂ) * (1 - a) * (1 - b) * (1 - v) ^ 4 +
        (1 / 36 : ℂ) * (1 - a) * (1 - v) ^ 6 + (1 / 36 : ℂ) * (1 - b) * (1 - v) ^ 6 +
        (1 / 6 : ℂ) * (1 - a) * (1 - b) * (1 - v) ^ 5 +
        (1 / 9 : ℂ) * (1 - a) * (1 - b) * (1 - v) ^ 6) := by
  have h252 := exact_H10_2_integer_identity a b v
  have h252_ne : (252 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h252_ne
  calc
    (252 : ℂ) * ((10 : ℂ) * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v))))
      = (252 : ℂ) * 10 * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v))) := by ring
    _ = _ := h252
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- **Stage 0 Quantitative Local Ball Theorem for `H_10^(2)(a, b, v)` at `DELTA_LOCAL = 1/10`**:
    For ALL `(a, b, v)` in the closed unit polydisk `‖a‖ ≤ 1, ‖b‖ ≤ 1, ‖v‖ ≤ 1` with
    `(a, b, v) ≠ (1, 1, 1)` and `max(‖a - 1‖, ‖b - 1‖, ‖v - 1‖) ≤ 1 / 10`, we have STRICTLY:
      `1 < ‖10 * H_10^(2)(a, b, v)‖`.
    This closes the exact neighborhood around the unique extremal point `(1, 1, 1)` for
    Stage 1c of the outward-rounded Rust certifier and proves strict uniqueness! -/
theorem stage0_H10_2_local_ball {a b v : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hne : a ≠ 1 ∨ b ≠ 1 ∨ v ≠ 1)
    (ha_ball : ‖a - 1‖ ≤ 1 / 10) (hb_ball : ‖b - 1‖ ≤ 1 / 10) (hv_ball : ‖v - 1‖ ≤ 1 / 10) :
    1 < ‖(10 : ℂ) * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v)))‖ := by
  set da : ℂ := 1 - a
  set db : ℂ := 1 - b
  set dv : ℂ := 1 - v
  have ha_eq : a = 1 - da := by dsimp [da]; ring
  have hb_eq : b = 1 - db := by dsimp [db]; ring
  have hv_eq : v = 1 - dv := by dsimp [dv]; ring
  have hda : ‖da‖ ≤ 1 / 10 := by
    have : da = -(a - 1) := by dsimp [da]; ring
    rw [this, norm_neg]; exact ha_ball
  have hdb : ‖db‖ ≤ 1 / 10 := by
    have : db = -(b - 1) := by dsimp [db]; ring
    rw [this, norm_neg]; exact hb_ball
  have hdv : ‖dv‖ ≤ 1 / 10 := by
    have : dv = -(v - 1) := by dsimp [dv]; ring
    rw [this, norm_neg]; exact hv_ball
  set xa := da.re; set ya := da.im
  set xb := db.re; set yb := db.im
  set xv := dv.re; set yv := dv.im
  have hda_sq : xa ^ 2 + ya ^ 2 = ‖da‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdb_sq : xb ^ 2 + yb ^ 2 = ‖db‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdv_sq : xv ^ 2 + yv ^ 2 = ‖dv‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdisk_a : xa ^ 2 + ya ^ 2 ≤ 2 * xa := by
    have hns : Complex.normSq a ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [ha_eq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hns
    linarith
  have hdisk_b : xb ^ 2 + yb ^ 2 ≤ 2 * xb := by
    have hns : Complex.normSq b ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
    rw [hb_eq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hns
    linarith
  have hdisk_v : xv ^ 2 + yv ^ 2 ≤ 2 * xv := by
    have hns : Complex.normSq v ≤ 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
    rw [hv_eq, Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hns
    linarith
  have hxa_nn : 0 ≤ xa := by nlinarith [sq_nonneg xa, sq_nonneg ya]
  have hxb_nn : 0 ≤ xb := by nlinarith [sq_nonneg xb, sq_nonneg yb]
  have hxv_nn : 0 ≤ xv := by nlinarith [sq_nonneg xv, sq_nonneg yv]
  have hya_le : |ya| ≤ 1 / 10 := le_trans (Complex.abs_im_le_norm da) hda
  have hyb_le : |yb| ≤ 1 / 10 := le_trans (Complex.abs_im_le_norm db) hdb
  have hyv_le : |yv| ≤ 1 / 10 := le_trans (Complex.abs_im_le_norm dv) hdv
  set S : ℝ := ‖da‖ ^ 2 + ‖db‖ ^ 2 + 6 * ‖dv‖ ^ 2
  set X : ℝ := xa + xb + 6 * xv
  set s : ℝ := X - S / 2
  have hS_pos : 0 < S := by
    rcases hne with h1 | h2 | h3
    · have : 0 < ‖da‖ := norm_pos_iff.mpr (by dsimp [da]; exact sub_ne_zero.mpr (Ne.symm h1))
      dsimp [S]; nlinarith [norm_nonneg db, norm_nonneg dv]
    · have : 0 < ‖db‖ := norm_pos_iff.mpr (by dsimp [db]; exact sub_ne_zero.mpr (Ne.symm h2))
      dsimp [S]; nlinarith [norm_nonneg da, norm_nonneg dv]
    · have : 0 < ‖dv‖ := norm_pos_iff.mpr (by dsimp [dv]; exact sub_ne_zero.mpr (Ne.symm h3))
      dsimp [S]; nlinarith [norm_nonneg da, norm_nonneg db]
  have hs_nn : 0 ≤ s := by
    dsimp [s, X, S]; linarith [hda_sq, hdb_sq, hdv_sq, hdisk_a, hdisk_b, hdisk_v]
  -- Exact decomposition Z = (1 + L + Q2 + R3) + R4 (with opaque R4 to keep local context tiny!)
  set Z : ℂ := (10 : ℂ) * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v)))
  set L : ℂ := (1 / 9 : ℂ) * da + (1 / 9 : ℂ) * db + (2 / 3 : ℂ) * dv
  set Q2 : ℂ := (1 / 36 : ℂ) * da * db + (1 / 6 : ℂ) * da * dv + (1 / 6 : ℂ) * db * dv + (5 / 12 : ℂ) * dv ^ 2
  set R3 : ℂ := (1 / 14 : ℂ) * da * db * dv + (5 / 28 : ℂ) * da * dv ^ 2 + (5 / 28 : ℂ) * db * dv ^ 2 + (5 / 21 : ℂ) * dv ^ 3
  obtain ⟨R4, hZ_eq, hR4_dv2⟩ : ∃ R4 : ℂ, Z = (1 + L + Q2 + R3) + R4 ∧ ‖R4‖ ≤ (1 / 150 : ℝ) * ‖dv‖ ^ 2 :=
    ⟨_, h10_2_taylor_decomp a b v, h10_2_r4_bound hda hdb hdv⟩
  -- Bound 1: ‖R4‖ ≤ (1 / 900) * S
  have hR4_S : ‖R4‖ ≤ (1 / 900 : ℝ) * S := by
    have h6 : 6 * ‖dv‖ ^ 2 ≤ S := by dsimp [S]; nlinarith only [sq_nonneg ‖da‖, sq_nonneg ‖db‖]
    linarith only [hR4_dv2, h6]
  -- Bound 2: ‖L‖ ≤ 8/90, ‖Q2‖ ≤ 7/900, ‖R3‖ ≤ (1/100) * S
  have hL_norm : ‖L‖ ≤ 8 / 90 := by
    have h1 : ‖L‖ ≤ (1 / 9) * ‖da‖ + (1 / 9) * ‖db‖ + (2 / 3) * ‖dv‖ := by
      dsimp [L]
      refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_ <;>
        (simp only [norm_mul, norm_div, Complex.norm_ofNat, norm_one]; exact le_rfl)
    linarith only [h1, hda, hdb, hdv]
  have hQ2_norm : ‖Q2‖ ≤ 7 / 900 := by
    have h1 : ‖Q2‖ ≤ (1 / 36) * ‖da‖ * ‖db‖ + (1 / 6) * ‖da‖ * ‖dv‖ + (1 / 6) * ‖db‖ * ‖dv‖ + (5 / 12) * ‖dv‖ ^ 2 := by
      dsimp [Q2]
      refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_) ?_ <;>
        (simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, norm_one]; exact le_rfl)
    nlinarith only [h1, hda, hdb, hdv, norm_nonneg da, norm_nonneg db, norm_nonneg dv]
  have hR3_norm : ‖R3‖ ≤ (1 / 100 : ℝ) * S := by
    have h1 : ‖R3‖ ≤ (1 / 14) * ‖da‖ * ‖db‖ * ‖dv‖ + (5 / 28) * ‖da‖ * ‖dv‖ ^ 2 +
        (5 / 28) * ‖db‖ * ‖dv‖ ^ 2 + (5 / 21) * ‖dv‖ ^ 3 := by
      dsimp [R3]
      refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_) ?_ <;>
        (simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat, norm_one]; exact le_rfl)
    have ht1 : ‖da‖ * ‖db‖ * ‖dv‖ ≤ (1 / 20 : ℝ) * (‖da‖ ^ 2 + ‖db‖ ^ 2) := by
      have hab : ‖da‖ * ‖db‖ ≤ (‖da‖ ^ 2 + ‖db‖ ^ 2) / 2 := by nlinarith only [sq_nonneg (‖da‖ - ‖db‖)]
      calc ‖da‖ * ‖db‖ * ‖dv‖ ≤ ((‖da‖ ^ 2 + ‖db‖ ^ 2) / 2) * (1 / 10) :=
            mul_le_mul hab hdv (norm_nonneg _) (by positivity)
        _ = (1 / 20) * (‖da‖ ^ 2 + ‖db‖ ^ 2) := by ring
    have ht2 : ‖da‖ * ‖dv‖ ^ 2 ≤ (1 / 10 : ℝ) * ‖dv‖ ^ 2 := mul_le_mul_of_nonneg_right hda (sq_nonneg _)
    have ht3 : ‖db‖ * ‖dv‖ ^ 2 ≤ (1 / 10 : ℝ) * ‖dv‖ ^ 2 := mul_le_mul_of_nonneg_right hdb (sq_nonneg _)
    have ht4 : ‖dv‖ ^ 3 ≤ (1 / 10 : ℝ) * ‖dv‖ ^ 2 := by
      rw [show ‖dv‖ ^ 3 = ‖dv‖ * ‖dv‖ ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hdv (sq_nonneg _)
    dsimp [S]
    linarith only [h1, ht1, ht2, ht3, ht4, sq_nonneg ‖da‖, sq_nonneg ‖db‖, sq_nonneg ‖dv‖]
  -- Bound 3: O(δ² X) bounds on 2*Re(L)*Re(Q2), 2*Im(L)*Im(Q2), and 2*Re(R3)!
  have hL_re : L.re = X / 9 := by
    dsimp [L, X, xa, xb, xv]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
    ring
  have hL_im : L.im = (ya + yb + 6 * yv) / 9 := by
    dsimp [L, ya, yb, yv]
    simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
    ring
  have h_reL_reQ2 : -(14 / 8100 : ℝ) * X ≤ 2 * L.re * Q2.re := by
    have hX_nn : 0 ≤ X := by dsimp [X]; linarith only [hxa_nn, hxb_nn, hxv_nn]
    have hq : |Q2.re| ≤ 7 / 900 := le_trans (Complex.abs_re_le_norm Q2) hQ2_norm
    rw [hL_re]
    nlinarith only [hX_nn, (abs_le.mp hq).1, (abs_le.mp hq).2]
  have h_imL_imQ2 : -(28 / 8100 : ℝ) * X ≤ 2 * L.im * Q2.im := by
    have hLim_abs : |L.im| ≤ 8 / 90 := le_trans (Complex.abs_im_le_norm L) hL_norm
    have hQ2_im_eq : Q2.im = (1 / 36) * (xa * yb + xb * ya) + (1 / 6) * (xa * yv + xv * ya + xb * yv + xv * yb) + (5 / 6) * (xv * yv) := by
      dsimp [Q2, xa, ya, xb, yb, xv, yv]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
      ring
    have hQ2_im_abs : |Q2.im| ≤ (7 / 360 : ℝ) * X := by
      rw [hQ2_im_eq]
      have htri : ∀ u v w : ℝ, |u + v + w| ≤ |u| + |v| + |w| := fun u v w =>
        le_trans (abs_add_le (u + v) w) (by linarith only [abs_add_le u v])
      have ha1 : |(1 / 36) * (xa * yb + xb * ya)| ≤ (1 / 36) * (xa * |yb| + xb * |ya|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 36)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_trans (abs_add_le (xa * yb) (xb * ya)) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hxa_nn, abs_of_nonneg hxb_nn]
      have ha2 : |(1 / 6) * (xa * yv + xv * ya + xb * yv + xv * yb)| ≤
          (1 / 6) * (xa * |yv| + xv * |ya| + xb * |yv| + xv * |yb|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h4 : |xa * yv + xv * ya + xb * yv + xv * yb| ≤
            |xa * yv| + |xv * ya| + |xb * yv| + |xv * yb| :=
          le_trans (abs_add_le (xa * yv + xv * ya + xb * yv) (xv * yb))
            (by linarith only [htri (xa * yv) (xv * ya) (xb * yv)])
        refine le_trans h4 ?_
        simp only [abs_mul, abs_of_nonneg hxa_nn, abs_of_nonneg hxb_nn, abs_of_nonneg hxv_nn]
        exact le_rfl
      have ha3 : |(5 / 6) * (xv * yv)| = (5 / 6) * (xv * |yv|) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6), abs_of_nonneg hxv_nn]
      have h1 : |(1 / 36) * (xa * yb + xb * ya) + (1 / 6) * (xa * yv + xv * ya + xb * yv + xv * yb) + (5 / 6) * (xv * yv)| ≤
          (1 / 36) * (xa * |yb| + xb * |ya|) + (1 / 6) * (xa * |yv| + xv * |ya| + xb * |yv| + xv * |yb|) + (5 / 6) * (xv * |yv|) :=
        le_trans (htri _ _ _) (by linarith only [ha1, ha2, ha3])
      have m1 : xa * |yb| ≤ xa * (1 / 10) := mul_le_mul_of_nonneg_left hyb_le hxa_nn
      have m2 : xb * |ya| ≤ xb * (1 / 10) := mul_le_mul_of_nonneg_left hya_le hxb_nn
      have m3 : xa * |yv| ≤ xa * (1 / 10) := mul_le_mul_of_nonneg_left hyv_le hxa_nn
      have m4 : xv * |ya| ≤ xv * (1 / 10) := mul_le_mul_of_nonneg_left hya_le hxv_nn
      have m5 : xb * |yv| ≤ xb * (1 / 10) := mul_le_mul_of_nonneg_left hyv_le hxb_nn
      have m6 : xv * |yb| ≤ xv * (1 / 10) := mul_le_mul_of_nonneg_left hyb_le hxv_nn
      have m7 : xv * |yv| ≤ xv * (1 / 10) := mul_le_mul_of_nonneg_left hyv_le hxv_nn
      dsimp [X]
      linarith only [h1, m1, m2, m3, m4, m5, m6, m7]
    have hprod : |2 * L.im * Q2.im| ≤ (28 / 8100 : ℝ) * X := by
      have hEq : |2 * L.im * Q2.im| = 2 * |L.im| * |Q2.im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hEq]
      have hmul := mul_le_mul hLim_abs hQ2_im_abs (abs_nonneg _) (by norm_num)
      linarith only [hmul]
    linarith only [(abs_le.mp hprod).1]
  have h_reR3 : -(1 / 200 : ℝ) * X ≤ 2 * R3.re := by
    have h1 := abs_re_mul3_le (by norm_num : (0 : ℝ) ≤ 1 / 10) hxa_nn hxb_nn hxv_nn hda hdb hdv
    have h2 := abs_re_mul3_le (by norm_num : (0 : ℝ) ≤ 1 / 10) hxa_nn hxv_nn hxv_nn hda hdv hdv
    have h3 := abs_re_mul3_le (by norm_num : (0 : ℝ) ≤ 1 / 10) hxb_nn hxv_nn hxv_nn hdb hdv hdv
    have h4 := abs_re_mul3_le (by norm_num : (0 : ℝ) ≤ 1 / 10) hxv_nn hxv_nn hxv_nn hdv hdv hdv
    have hR3_re : R3.re = (1 / 14) * (da * db * dv).re + (5 / 28) * (da * dv * dv).re +
        (5 / 28) * (db * dv * dv).re + (5 / 21) * (dv * dv * dv).re := by
      have hsq : dv ^ 2 = dv * dv := sq dv
      have hcb : dv ^ 3 = dv * dv * dv := by ring
      dsimp [R3]
      rw [hsq, hcb]
      simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
      ring
    have habs : |R3.re| ≤ (1 / 400 : ℝ) * X := by
      rw [hR3_re]
      have htri : ∀ u1 u2 u3 u4 : ℝ, |u1 + u2 + u3 + u4| ≤ |u1| + |u2| + |u3| + |u4| := fun u1 u2 u3 u4 => by
        have t1 := abs_add_le (u1 + u2 + u3) u4
        have t2 := abs_add_le (u1 + u2) u3
        have t3 := abs_add_le u1 u2
        linarith only [t1, t2, t3]
      refine le_trans (htri _ _ _ _) ?_
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 14),
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 28), abs_of_pos (by norm_num : (0 : ℝ) < 5 / 21)]
      dsimp [X, xa, xb, xv] at h1 h2 h3 h4 ⊢
      linarith only [h1, h2, h3, h4]
    linarith only [(abs_le.mp habs).1]
  -- Bound 4: Main Quadratic Form `2 * L.re + ‖L‖^2 + 2 * Q2.re ≥ (5/324)*S + (2/9)*s`
  have hQuad : (5 / 324 : ℝ) * S + (2 / 9 : ℝ) * s ≤ 2 * L.re + ‖L‖ ^ 2 + 2 * Q2.re := by
    have hL2 : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hQ2_re : Q2.re = (1 / 36) * (xa * xb - ya * yb) + (1 / 6) * (xa * xv - ya * yv + xb * xv - yb * yv) +
        (5 / 12) * (xv ^ 2 - yv ^ 2) := by
      dsimp [Q2, xa, ya, xb, yb, xv, yv]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im]
      ring
    rw [hL2, hL_re, hL_im, hQ2_re]
    have hS_eq : S = xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2 := by
      dsimp [S]; linarith only [hda_sq, hdb_sq, hdv_sq]
    have hX_eq : X = S / 2 + s := by dsimp [s]; ring
    rw [hX_eq, hS_eq]
    -- Exact sum-of-squares certificate (zero nlinarith, pure ring + positivity!):
    have hdiff :
        2 * ((xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2) / 2 + s) / 9 +
          (((xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2) / 2 + s) / 9) ^ 2 +
          ((ya + yb + 6 * yv) / 9) ^ 2 +
          2 * ((1 / 36) * (xa * xb - ya * yb) + (1 / 6) * (xa * xv - ya * yv + xb * xv - yb * yv) +
            (5 / 12) * (xv ^ 2 - yv ^ 2)) -
        ((5 / 324 : ℝ) * (xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2) + (2 / 9 : ℝ) * s) =
        (15 / 324 : ℝ) * (ya + yb - 2 * yv) ^ 2 + (20 / 324 : ℝ) * (ya - yb) ^ 2 +
          (31 / 324 : ℝ) * (xa ^ 2 + xb ^ 2 + 6 * xv ^ 2) +
          (((xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2) / 2 + s) / 9) ^ 2 +
          (1 / 18 : ℝ) * (xa * xb) + (1 / 3 : ℝ) * (xa * xv) + (1 / 3 : ℝ) * (xb * xv) + (5 / 6 : ℝ) * xv ^ 2 := by
      ring
    have hnn : 0 ≤ (15 / 324 : ℝ) * (ya + yb - 2 * yv) ^ 2 + (20 / 324 : ℝ) * (ya - yb) ^ 2 +
        (31 / 324 : ℝ) * (xa ^ 2 + xb ^ 2 + 6 * xv ^ 2) +
        (((xa ^ 2 + ya ^ 2 + xb ^ 2 + yb ^ 2 + 6 * xv ^ 2 + 6 * yv ^ 2) / 2 + s) / 9) ^ 2 +
        (1 / 18 : ℝ) * (xa * xb) + (1 / 3 : ℝ) * (xa * xv) + (1 / 3 : ℝ) * (xb * xv) + (5 / 6 : ℝ) * xv ^ 2 := by
      positivity
    linarith only [hdiff, hnn]
  -- Bound 5: Cross term `2 * Re((L + Q2) * conj(R3)) ≥ -2 * (8/90 + 7/900) * (1/100) * S`
  have h_LQ_R3 : -(1 / 500 : ℝ) * S ≤ 2 * ((L + Q2).re * R3.re + (L + Q2).im * R3.im) := by
    have hprod : |((L + Q2) * starRingEnd ℂ R3).re| ≤ ‖L + Q2‖ * ‖R3‖ := by
      calc |((L + Q2) * starRingEnd ℂ R3).re| ≤ ‖(L + Q2) * starRingEnd ℂ R3‖ := Complex.abs_re_le_norm _
        _ = ‖L + Q2‖ * ‖starRingEnd ℂ R3‖ := norm_mul _ _
        _ = ‖L + Q2‖ * ‖R3‖ := by rw [Complex.norm_conj]
    have hre_eq : ((L + Q2) * starRingEnd ℂ R3).re = (L + Q2).re * R3.re + (L + Q2).im * R3.im := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hre_eq] at hprod
    have hLQ : ‖L + Q2‖ ≤ 87 / 900 := by
      calc ‖L + Q2‖ ≤ ‖L‖ + ‖Q2‖ := norm_add_le _ _
        _ ≤ 8 / 90 + 7 / 900 := add_le_add hL_norm hQ2_norm
        _ = 87 / 900 := by norm_num
    have hmul : ‖L + Q2‖ * ‖R3‖ ≤ (87 / 90000 : ℝ) * S := by
      calc ‖L + Q2‖ * ‖R3‖ ≤ (87 / 900) * ((1 / 100) * S) :=
            mul_le_mul hLQ hR3_norm (norm_nonneg _) (by norm_num)
        _ = (87 / 90000) * S := by ring
    linarith only [(abs_le.mp hprod).1, hmul, hS_pos]
  -- Combine into `‖1 + L + Q2 + R3‖^2 > (1 + (1/900)*S)^2`!
  set Z3 : ℂ := 1 + L + Q2 + R3
  have hZ3_sq : ‖Z3‖ ^ 2 =
      1 + (2 * L.re + ‖L‖ ^ 2 + 2 * Q2.re) + 2 * L.re * Q2.re + 2 * L.im * Q2.im +
      2 * R3.re + 2 * ((L + Q2).re * R3.re + (L + Q2).im * R3.im) + ‖Q2‖ ^ 2 + ‖R3‖ ^ 2 := by
    have h1 : ‖Z3‖ ^ 2 = Z3.re ^ 2 + Z3.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hL2 : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hQ2_2 : ‖Q2‖ ^ 2 = Q2.re ^ 2 + Q2.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hR3_2 : ‖R3‖ ^ 2 = R3.re ^ 2 + R3.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, hL2, hQ2_2, hR3_2]
    dsimp [Z3]
    ring
  have hS_le : S ≤ 8 / 100 := by
    dsimp [S]
    nlinarith only [hda, hdb, hdv, norm_nonneg da, norm_nonneg db, norm_nonneg dv]
  have hZ3_gt : (1 + (1 / 900 : ℝ) * S) ^ 2 < ‖Z3‖ ^ 2 := by
    rw [hZ3_sq]
    have hX_split : X = S / 2 + s := by dsimp [s]; ring
    rw [hX_split] at h_reL_reQ2 h_imL_imQ2 h_reR3
    have hS2 : S ^ 2 ≤ (8 / 100 : ℝ) * S := by nlinarith only [hS_le, hS_pos]
    nlinarith only [hQuad, h_reL_reQ2, h_imL_imQ2, h_reR3, h_LQ_R3, hS_pos, hs_nn, hS2,
      sq_nonneg ‖Q2‖, sq_nonneg ‖R3‖]
  have hZ3_lin : 1 + (1 / 900 : ℝ) * S < ‖Z3‖ := by
    nlinarith only [hZ3_gt, norm_nonneg Z3, hS_pos]
  have hrev : ‖Z3‖ - ‖R4‖ ≤ ‖Z‖ := by
    rw [hZ_eq]
    have h1 := norm_sub_le (Z3 + R4) R4
    rw [add_sub_cancel_right] at h1
    linarith only [h1]
  linarith only [hZ3_lin, hR4_S, hrev]

end DualSmaleN10
