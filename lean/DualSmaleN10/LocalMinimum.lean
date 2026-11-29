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


/-! ### Exact Shift Expansion of `n * P1Form n (1 + δ)` and Genuine Strict Local Minimum on `P1Form` -/

private lemma elemSym_eq_zero_of_lt_local : ∀ (m : ℕ) (v : Fin m → ℂ) (k : ℕ), m < k → elemSym m v k = 0 := by
  intro m
  induction m with
  | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
  | succ m ihn =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSym]
      rw [ihn _ (k + 1) (by omega), ihn _ k (by omega), mul_zero, add_zero]

private noncomputable def betaCoeff (p q : ℕ) : ℂ :=
  ((Nat.factorial p * Nat.factorial q : ℕ) : ℂ) / ((Nat.factorial (p + q + 1) : ℕ) : ℂ)

private lemma betaCoeff_pascal (p q : ℕ) :
    betaCoeff (p + 1) q + betaCoeff p (q + 1) = betaCoeff p q := by
  unfold betaCoeff
  have h1 : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
  have h2 : p + (q + 1) + 1 = (p + q + 1) + 1 := by omega
  rw [h1, h2]
  have hd1 : ((Nat.factorial (p + q + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd2 : ((Nat.factorial ((p + q + 1) + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf : ((Nat.factorial ((p + q + 1) + 1) : ℕ) : ℂ) =
      (((p + q + 2 : ℕ) : ℂ)) * ((Nat.factorial (p + q + 1) : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfp : ((Nat.factorial (p + 1) : ℕ) : ℂ) = (((p + 1 : ℕ) : ℂ)) * ((Nat.factorial p : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfq : ((Nat.factorial (q + 1) : ℕ) : ℂ) = (((q + 1 : ℕ) : ℂ)) * ((Nat.factorial q : ℕ) : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [← add_div]
  rw [div_eq_div_iff hd2 hd1]
  push_cast
  rw [hf, hfp, hfq]
  push_cast
  ring

private lemma betaSum_shift :
    ∀ (d p q : ℕ) (δ : Fin d → ℂ),
      ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ k) j =
      ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * betaCoeff (p + d - m) (q + m) * elemSym d δ m := by
  intro d
  induction d with
  | zero =>
    intro p q δ
    simp [elemSym]
  | succ d ih =>
    intro p q δ
    set δ' : Fin d → ℂ := fun k => δ k.castSucc
    set a : ℂ := δ (Fin.last d)
    have hsplit :
        ∑ j ∈ Finset.range (d + 2), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym (d + 1) (fun k => 1 + δ k) j =
        (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff (p + 1) (q + j) * elemSym d (fun k => 1 + δ' k) j) -
        a * (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p ((q + 1) + j) * elemSym d (fun k => 1 + δ' k) j) := by
      rw [Finset.sum_range_succ']
      have he0 : elemSym (d + 1) (fun k => 1 + δ k) 0 = 1 := rfl
      rw [he0]
      have hterm :
          ∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym (d + 1) (fun k => 1 + δ k) (j + 1) =
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) (j + 1)) -
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ j * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) j) -
          a * (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ j * betaCoeff p ((q + 1) + j) * elemSym d (fun k => 1 + δ' k) j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hqeq : q + (j + 1) = (q + 1) + j := by omega
        rw [hqeq]
        change (-1 : ℂ) ^ (j + 1) * betaCoeff p ((q + 1) + j) *
            (elemSym d (fun k => 1 + δ' k) (j + 1) + (1 + a) * elemSym d (fun k => 1 + δ' k) j) = _
        rw [pow_succ]; ring
      rw [hterm]
      have hshift_back :
          (∑ j ∈ Finset.range (d + 1),
            (-1 : ℂ) ^ (j + 1) * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) (j + 1)) +
          (-1 : ℂ) ^ 0 * betaCoeff p (q + 0) * 1 =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j := by
        have hzero : elemSym d (fun k => 1 + δ' k) (d + 1) = 0 :=
          elemSym_eq_zero_of_lt_local d _ (d + 1) (by omega)
        have h1 := Finset.sum_range_succ
          (fun j => (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) (d + 1)
        have h2 := Finset.sum_range_succ'
          (fun j => (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) (d + 1)
        have he0' : elemSym d (fun k => 1 + δ' k) 0 = 1 := by cases d <;> rfl
        rw [hzero, mul_zero, add_zero] at h1
        rw [he0'] at h2
        rw [← h1, h2]
      have hdiff :
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + j) * elemSym d (fun k => 1 + δ' k) j) -
          (∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff p (q + (j + 1)) * elemSym d (fun k => 1 + δ' k) j) =
          ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * betaCoeff (p + 1) (q + j) * elemSym d (fun k => 1 + δ' k) j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hp := betaCoeff_pascal p (q + j)
        have hqeq : q + j + 1 = q + (j + 1) := by omega
        rw [hqeq] at hp
        linear_combination (-1 : ℂ) ^ j * elemSym d (fun k => 1 + δ' k) j * (-hp)
      linear_combination hshift_back + hdiff
    rw [hsplit, ih (p + 1) q δ', ih p (q + 1) δ']
    symm
    rw [Finset.sum_range_succ']
    have he0 : elemSym (d + 1) δ 0 = 1 := rfl
    rw [he0]
    have hsplitR :
        ∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + (d + 1) - (m + 1)) (q + (m + 1)) * elemSym (d + 1) δ (m + 1) =
        (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) * elemSym d δ' (m + 1)) -
        a * (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ m * betaCoeff (p + d - m) ((q + 1) + m) * elemSym d δ' m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have hi1 : p + (d + 1) - (m + 1) = p + 1 + d - (m + 1) := by omega
      have hi2 : p + (d + 1) - (m + 1) = p + d - m := by omega
      have hq1 : q + (m + 1) = (q + 1) + m := by omega
      rw [hi1]
      have hcoeff_eq : betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) = betaCoeff (p + d - m) ((q + 1) + m) := by
        rw [← hi1, hi2, hq1]
      rw [hcoeff_eq]
      change (-1 : ℂ) ^ (m + 1) * betaCoeff (p + d - m) ((q + 1) + m) *
          (elemSym d δ' (m + 1) + a * elemSym d δ' m) = _
      rw [pow_succ]; ring
    rw [hsplitR]
    have hshiftR :
        (∑ m ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ (m + 1) * betaCoeff (p + 1 + d - (m + 1)) (q + (m + 1)) * elemSym d δ' (m + 1)) +
        (-1 : ℂ) ^ 0 * betaCoeff (p + (d + 1) - 0) (q + 0) * 1 =
        ∑ m ∈ Finset.range (d + 1), (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m := by
      have hzero : elemSym d δ' (d + 1) = 0 := elemSym_eq_zero_of_lt_local d δ' (d + 1) (by omega)
      have h1 := Finset.sum_range_succ
        (fun m => (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m) (d + 1)
      have h2 := Finset.sum_range_succ'
        (fun m => (-1 : ℂ) ^ m * betaCoeff (p + 1 + d - m) (q + m) * elemSym d δ' m) (d + 1)
      have he0' : elemSym d δ' 0 = 1 := by cases d <;> rfl
      rw [hzero, mul_zero, add_zero] at h1
      rw [he0'] at h2
      have h0eq : p + (d + 1) - 0 = p + 1 + d - 0 := by omega
      rw [h0eq, ← h1, h2]
    linear_combination hshiftR

/-- **Exact Shifted Expansion of `n * P1Form n (1 + δ)` (ALL `n ≥ 2`)**:
    Around the unique extremal point `w = (1, ..., 1)`,
      `n * P1Form n (fun k => 1 + δ k) = ∑_{m=0}^{n-2} ((-1)^m / C(n - 1, m)) * elemSym (n - 2) δ m`. -/
theorem n_mul_P1Form_shift {n : ℕ} (hn : 2 ≤ n) (δ : Fin (n - 2) → ℂ) :
    (n : ℂ) * P1Form n (fun k => 1 + δ k) =
      ∑ m ∈ Finset.range (n - 1),
        ((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m := by
  have h1 : P1Form n (fun k => 1 + δ k) =
      ∑ j ∈ Finset.range ((n - 2) + 1),
        (-1 : ℂ) ^ j * betaCoeff 1 (0 + j) * elemSym (n - 2) (fun k => 1 + δ k) j := by
    unfold P1Form symMultiaffine
    apply Finset.sum_congr rfl
    intro j _
    unfold betaCoeff
    simp only [Nat.factorial_one, one_mul, zero_add]
    have hf : ((Nat.factorial (1 + j + 1) : ℕ) : ℂ) =
        (((j + 1) * (j + 2) : ℕ) : ℂ) * ((Nat.factorial j : ℕ) : ℂ) := by
      have hnat : Nat.factorial (1 + j + 1) = ((j + 1) * (j + 2)) * Nat.factorial j := by
        rw [show 1 + j + 1 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast hnat
    have hfj : ((Nat.factorial j : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hden : (((j + 1) * (j + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [hf]
    field_simp [hfj, hden]
  rw [h1, betaSum_shift (n - 2) 1 0 δ, Finset.mul_sum]
  have hrange : (n - 2) + 1 = n - 1 := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_le : m ≤ n - 1 := by
    have := Finset.mem_range.mp hm; omega
  unfold betaCoeff
  have hi : 1 + (n - 2) - m = (n - 1) - m := by omega
  have htot : (n - 1) - m + (0 + m) + 1 = n := by omega
  rw [hi, htot, zero_add]
  have hch_fac : Nat.choose (n - 1) m * (Nat.factorial m * Nat.factorial ((n - 1) - m)) =
      Nat.factorial (n - 1) := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hm_le
  have hfn : Nat.factorial n = n * Nat.factorial (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hch_ne : (Nat.choose (n - 1) m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos hm_le))
  have hfn_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfn_c : (Nat.factorial n : ℂ) = (n : ℂ) * (Nat.factorial (n - 1) : ℂ) := by exact_mod_cast hfn
  have hch_c : (Nat.choose (n - 1) m : ℂ) * ((Nat.factorial m : ℂ) * (Nat.factorial ((n - 1) - m) : ℂ)) =
      (Nat.factorial (n - 1) : ℂ) := by exact_mod_cast hch_fac
  field_simp [hch_ne, hfn_ne]
  push_cast
  rw [hfn_c, ← hch_c]
  ring

private lemma elemSym_zero (m : ℕ) (v : Fin m → ℂ) : elemSym m v 0 = 1 := by
  cases m <;> rfl

private lemma elemSym_one : ∀ (m : ℕ) (v : Fin m → ℂ), elemSym m v 1 = ∑ i : Fin m, v i := by
  intro m
  induction m with
  | zero => intro v; simp [elemSym]
  | succ m ih =>
    intro v
    rw [Fin.sum_univ_castSucc]
    have he0 : elemSym m (fun i => v i.castSucc) 0 = 1 := by cases m <;> rfl
    change elemSym m (fun i => v i.castSucc) 1 + v (Fin.last m) * elemSym m (fun i => v i.castSucc) 0 = _
    rw [ih, he0, mul_one]

private lemma two_mul_elemSym_two :
    ∀ (m : ℕ) (v : Fin m → ℂ),
      2 * elemSym m v 2 = (∑ i : Fin m, v i) ^ 2 - ∑ i : Fin m, (v i) ^ 2 := by
  intro m
  induction m with
  | zero => intro v; simp [elemSym]
  | succ m ih =>
    intro v
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    change 2 * (elemSym m (fun i => v i.castSucc) 2 +
        v (Fin.last m) * elemSym m (fun i => v i.castSucc) 1) = _
    rw [mul_add, ih, elemSym_one]
    ring

private lemma norm_elemSym_le_choose_mul_pow :
    ∀ (m k : ℕ) (v : Fin m → ℂ) {M : ℝ}, 0 ≤ M → (∀ i, ‖v i‖ ≤ M) →
      ‖elemSym m v k‖ ≤ (Nat.choose m k : ℝ) * M ^ k := by
  intro m
  induction m with
  | zero =>
    intro k v M hM _
    cases k with
    | zero => simp [elemSym]
    | succ k => simp [elemSym]
  | succ m ih =>
    intro k v M hM hv
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      change ‖elemSym m (fun i => v i.castSucc) (k + 1) +
          v (Fin.last m) * elemSym m (fun i => v i.castSucc) k‖ ≤ _
      have h1 := ih (k + 1) (fun i => v i.castSucc) hM (fun i => hv i.castSucc)
      have h2 := ih k (fun i => v i.castSucc) hM (fun i => hv i.castSucc)
      have hlast : ‖v (Fin.last m)‖ ≤ M := hv (Fin.last m)
      have hch : (Nat.choose (m + 1) (k + 1) : ℝ) = (Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hch]
      calc ‖elemSym m (fun i => v i.castSucc) (k + 1) +
              v (Fin.last m) * elemSym m (fun i => v i.castSucc) k‖
          ≤ ‖elemSym m (fun i => v i.castSucc) (k + 1)‖ +
              ‖v (Fin.last m)‖ * ‖elemSym m (fun i => v i.castSucc) k‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ (Nat.choose m (k + 1) : ℝ) * M ^ (k + 1) +
              M * ((Nat.choose m k : ℝ) * M ^ k) := by
            gcongr
        _ = ((Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ)) * M ^ (k + 1) := by
            rw [pow_succ]; ring

/-- **Genuine All-`n` Strict Local Minimum Theorem on `P1Form n w` (ALL `n ≥ 3`)**:
    Connects `universal_local_quadratic_lower_bound` directly to `n * P1Form n w` via the exact
    shifted expansion `n_mul_P1Form_shift`. For EVERY degree `n ≥ 3` and EVERY `w : Fin (n - 2) → ℂ`
    in the closed unit polydisk (`∀ k, ‖w k‖ ≤ 1`) within the explicit radius
    `‖w k - 1‖ ≤ 1 / (8 * n^4)`:
      `1 + (n / (2 * (n-1)^2 * (n-2))) * ∑ (Im w_k)^2 + (1 / (2 * (n-1))) * ∑ (Re w_k - 1)^2`
      `≤ ‖n * P1Form n w‖^2`.
    In particular, whenever `∃ k, w k ≠ 1`, strictly `1 / n < ‖P1Form n w‖`. -/
theorem dual_smale_strict_local_minimum {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → ℂ)
    (hdisk : ∀ k : Fin (n - 2), ‖w k‖ ≤ 1)
    (hradius : ∀ k : Fin (n - 2), ‖w k - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4)) :
    1 + ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (w k).im ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, ((w k).re - 1) ^ 2)
      ≤ ‖(n : ℂ) * P1Form n w‖ ^ 2 := by
  set δ : Fin (n - 2) → ℂ := fun k => w k - 1
  have hw_eq : w = fun k => 1 + δ k := by ext k; simp [δ]
  set x : Fin (n - 2) → ℝ := fun k => (δ k).re
  set y : Fin (n - 2) → ℝ := fun k => (δ k).im
  have hx_eq : ∀ k, x k = (w k).re - 1 := fun k => by simp [x, δ]
  have hy_eq : ∀ k, y k = (w k).im := fun k => by simp [y, δ]
  have hdisk_xy : ∀ k, 2 * x k + (x k) ^ 2 + (y k) ^ 2 ≤ 0 := by
    intro k
    have hns : Complex.normSq (w k) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [hdisk k, norm_nonneg (w k)]
    rw [Complex.normSq_apply] at hns
    have h1 := hx_eq k; have h2 := hy_eq k
    have hsq : 2 * x k + (x k) ^ 2 + (y k) ^ 2 = (w k).re * (w k).re + (w k).im * (w k).im - 1 := by
      rw [h1, h2]; ring
    linarith [hns, hsq]
  have hx_nonpos : ∀ k, x k ≤ 0 := fun k => by nlinarith [hdisk_xy k, sq_nonneg (x k), sq_nonneg (y k)]
  set ρ : ℝ := 1 / (8 * (n : ℝ) ^ 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_half : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn4 : (3 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn3 4
    linarith
  set S : ℝ := ∑ k : Fin (n - 2), ‖δ k‖ ^ 2
  have hS_xy : S = (∑ k, (x k) ^ 2) + (∑ k, (y k) ^ 2) := by
    dsimp [S]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [x, y]; ring
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  -- Exact decomposition n * P1Form n w = 1 + A + B + R3
  have hexp := n_mul_P1Form_shift (by omega : 2 ≤ n) δ
  rw [← hw_eq] at hexp
  set A : ℂ := -(1 / (((n - 1 : ℕ) : ℂ))) * (∑ k : Fin (n - 2), δ k)
  set B : ℂ := (2 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) * elemSym (n - 2) δ 2
  set R3 : ℂ := ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
      ((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m
  have hZ_eq : (n : ℂ) * P1Form n w = 1 + A + B + R3 := by
    rw [hexp]
    have hpart : ∀ f : ℕ → ℂ,
        ∑ m ∈ Finset.range (n - 1), f m =
          (∑ m ∈ (Finset.range (n - 1)).filter (fun m => m < 3), f m) +
          (∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), f m) := by
      intro f
      have h := (Finset.sum_filter_add_sum_filter_not (Finset.range (n - 1)) (fun m => m < 3) f).symm
      rw [h]; congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext m; simp [not_lt]
    rw [hpart]
    congr 1
    -- Evaluate the m < 3 terms (m = 0, 1, and optionally 2 when n ≥ 4)
    by_cases hn3eq : n = 3
    · subst hn3eq
      have hfilt : (Finset.range 2).filter (fun m => m < 3) = {0, 1} := by decide
      rw [hfilt, Finset.sum_pair (by decide)]
      have he2 : elemSym 1 δ 2 = 0 := elemSym_eq_zero_of_lt_local 1 δ 2 (by omega)
      dsimp [A, B]
      rw [elemSym_zero, elemSym_one, he2]
      norm_num [Nat.choose]
    · have hn4 : 4 ≤ n := by omega
      have hfilt : (Finset.range (n - 1)).filter (fun m => m < 3) = {0, 1, 2} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      rw [elemSym_zero, elemSym_one]
      have hc0 : (Nat.choose (n - 1) 0 : ℂ) = 1 := by simp
      have hc1 : (Nat.choose (n - 1) 1 : ℂ) = ((n - 1 : ℕ) : ℂ) := by simp
      have hc2 : (Nat.choose (n - 1) 2 : ℂ) = (((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ)) / 2 := by
        have hnat : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (n - 1) * (n - 1 - 1) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
          have hsub : n - 1 - 1 = n - 2 := by omega
          rw [hsub] at hdvd ⊢
          exact Nat.mul_div_cancel' hdvd
        have hc : (2 : ℂ) * (Nat.choose (n - 1) 2 : ℂ) = ((n - 1 : ℕ) : ℂ) * ((n - 2 : ℕ) : ℂ) := by
          exact_mod_cast hnat
        linear_combination hc / 2
      rw [hc0, hc1, hc2]
      dsimp [A, B]
      have h1ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2ne : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h1ne, h2ne]
      ring
  -- Real & imaginary parts of A and B
  have hA_cast : A = ((-(1 / ((n - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (∑ k : Fin (n - 2), δ k) := by
    dsimp [A]; push_cast; rfl
  have hAre : A.re = (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) := by
    rw [hA_cast, Complex.re_ofReal_mul, Complex.re_sum, Finset.sum_neg_distrib]
    dsimp [x]; ring
  have hAim : A.im = -(1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, y k) := by
    rw [hA_cast, Complex.im_ofReal_mul, Complex.im_sum]
  have hBre : B.re = (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
      (((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) - ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2)) := by
    have hB2 : B = (1 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) *
        ((∑ k : Fin (n - 2), δ k) ^ 2 - ∑ k : Fin (n - 2), (δ k) ^ 2) := by
      dsimp [B]
      rw [← two_mul_elemSym_two]
      ring
    rw [hB2]
    have hcoeff : (1 / ((((n - 1 : ℕ) : ℂ)) * (((n - 2 : ℕ) : ℂ)))) =
        ((1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.sub_re, sq, Complex.mul_re, Complex.re_sum, Complex.im_sum, Finset.sum_sub_distrib]
    dsimp [x, y]; ring
  -- Nonnegativity of (∑ x_k)^2 - ∑ x_k^2 since all x_k ≤ 0
  have hx_cross_nn : 0 ≤ (∑ k : Fin (n - 2), x k) ^ 2 - ∑ k : Fin (n - 2), (x k) ^ 2 := by
    have hsum_sq : (∑ k : Fin (n - 2), x k) ^ 2 =
        (∑ k : Fin (n - 2), (x k) ^ 2) +
        ∑ i : Fin (n - 2), ∑ j ∈ Finset.univ.erase i, x i * x j := by
      rw [sq, Finset.sum_mul]
      conv_lhs => arg 2; ext i; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    have hnn : 0 ≤ ∑ i : Fin (n - 2), ∑ j ∈ Finset.univ.erase i, x i * x j :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg_of_nonpos_of_nonpos (hx_nonpos i) (hx_nonpos j)))
    linarith only [hsum_sq, hnn]
  -- Norm bounds on A, B, R3
  have hM_le_S : ∀ k : Fin (n - 2), ‖δ k‖ ^ 2 ≤ S := fun k =>
    Finset.single_le_sum (fun i _ => sq_nonneg ‖δ i‖) (Finset.mem_univ k)
  have hA_norm : ‖A‖ ≤ (n : ℝ) * ρ := by
    dsimp [A]
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast]
    have hsum : ‖∑ k : Fin (n - 2), δ k‖ ≤ ((n - 2 : ℕ) : ℝ) * ρ := by
      calc ‖∑ k : Fin (n - 2), δ k‖ ≤ ∑ k : Fin (n - 2), ‖δ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (n - 2), ρ := Finset.sum_le_sum (fun k _ => hradius k)
        _ = ((n - 2 : ℕ) : ℝ) * ρ := by simp
    have h1 : (1 / ((n - 1 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * ρ) ≤ (n : ℝ) * ρ := by
      have hle : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by
        have h1_le_n : 1 ≤ n - 1 := by omega
        have h2_le_n : n - 2 ≤ n := by omega
        have hnat : n - 2 ≤ (n - 1) * n := le_trans h2_le_n (Nat.le_mul_of_pos_left n h1_le_n)
        exact_mod_cast hnat
      rw [div_mul_eq_mul_div, div_le_iff₀ h1_pos]
      nlinarith only [hle, hρ_pos]
    calc 1 / ((n - 1 : ℕ) : ℝ) * ‖∑ k : Fin (n - 2), δ k‖
        ≤ 1 / ((n - 1 : ℕ) : ℝ) * (((n - 2 : ℕ) : ℝ) * ρ) := by gcongr
      _ ≤ (n : ℝ) * ρ := h1
  have hB_norm : ‖B‖ ≤ (n : ℝ) * S := by
    dsimp [B]
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hsum_cs : (∑ k : Fin (n - 2), ‖δ k‖) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * S := by
      have hnn : (0 : ℝ) ≤ ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (‖δ i‖ - ‖δ j‖) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      have hexp_cs : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), (‖δ i‖ - ‖δ j‖) ^ 2 =
          2 * (((n - 2 : ℕ) : ℝ) * S - (∑ k : Fin (n - 2), ‖δ k‖) ^ 2) := by
        have h2 : ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), 2 * ‖δ i‖ * ‖δ j‖ =
            2 * (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
        dsimp [S]; ring
      linarith only [hnn, hexp_cs]
    have he2 : ‖elemSym (n - 2) δ 2‖ ≤ ((n - 2 : ℕ) : ℝ) * S := by
      have h2 := congrArg (fun z : ℂ => ‖z‖) (two_mul_elemSym_two (n - 2) δ)
      rw [norm_mul, Complex.norm_ofNat] at h2
      have htri : ‖(∑ i : Fin (n - 2), δ i) ^ 2 - ∑ i : Fin (n - 2), (δ i) ^ 2‖ ≤
          (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + S := by
        calc _ ≤ ‖(∑ i : Fin (n - 2), δ i) ^ 2‖ + ‖∑ i : Fin (n - 2), (δ i) ^ 2‖ := norm_sub_le _ _
          _ ≤ (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + ∑ i : Fin (n - 2), ‖(δ i) ^ 2‖ := by
              rw [norm_pow]
              exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (norm_sum_le _ _)
          _ = (∑ i : Fin (n - 2), ‖δ i‖) ^ 2 + S := by simp [S, norm_pow]
      have hge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
      nlinarith only [h2, htri, hsum_cs, hge1, hS_nonneg]
    have hcoeff_le : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) ≤ (n : ℝ) * S := by
      have hsimpl : 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) =
          (2 / ((n - 1 : ℕ) : ℝ)) * S := by field_simp [ne_of_gt h1_pos, ne_of_gt h2_pos]
      rw [hsimpl]
      have h2le : 2 / ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ h1_pos]
        have h1ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
        nlinarith only [hn3, h1ge2]
      exact mul_le_mul_of_nonneg_right h2le hS_nonneg
    calc 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ‖elemSym (n - 2) δ 2‖
        ≤ 2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * (((n - 2 : ℕ) : ℝ) * S) := by gcongr
      _ ≤ (n : ℝ) * S := hcoeff_le
  have hR3_norm : ‖R3‖ ≤ 2 * ρ * S := by
    set M : ℝ := Real.sqrt S
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg S
    have hM_sq : M ^ 2 = S := Real.sq_sqrt hS_nonneg
    have hδ_le_M : ∀ k : Fin (n - 2), ‖δ k‖ ≤ M := by
      intro k
      have hk := hM_le_S k
      calc ‖δ k‖ = Real.sqrt (‖δ k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt S := Real.sqrt_le_sqrt hk
    -- Also every ‖δ k‖ ≤ min(M, ρ)
    set M' : ℝ := min M ρ
    have hM'_nn : 0 ≤ M' := le_min hM_nn (le_of_lt hρ_pos)
    have hδ_le_M' : ∀ k : Fin (n - 2), ‖δ k‖ ≤ M' := fun k => le_min (hδ_le_M k) (hradius k)
    have hterm_R3 : ∀ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
        ‖((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m‖ ≤
          ρ ^ (m - 2) * S := by
      intro m hm
      have hm_lt : m < n - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hm_ge3 : 3 ≤ m := (Finset.mem_filter.mp hm).2
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      have hne := norm_elemSym_le_choose_mul_pow (n - 2) m δ hM'_nn hδ_le_M'
      have hch_le : (Nat.choose (n - 2) m : ℝ) ≤ (Nat.choose (n - 1) m : ℝ) := by
        exact_mod_cast Nat.choose_le_choose m (by omega : n - 2 ≤ n - 1)
      have hch_pos : (0 : ℝ) < (Nat.choose (n - 1) m : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : m ≤ n - 1)
      have hpow : M' ^ m ≤ ρ ^ (m - 2) * S := by
        have hm_eq : m = (m - 2) + 2 := by omega
        rw [hm_eq, pow_add]
        have h1 : M' ^ (m - 2) ≤ ρ ^ (m - 2) := pow_le_pow_left₀ hM'_nn (min_le_right M ρ) _
        have h2 : M' ^ 2 ≤ S := by
          rw [← hM_sq]; exact pow_le_pow_left₀ hM'_nn (min_le_left M ρ) 2
        exact mul_le_mul h1 h2 (sq_nonneg M') (pow_nonneg (le_of_lt hρ_pos) _)
      calc 1 / (Nat.choose (n - 1) m : ℝ) * ‖elemSym (n - 2) δ m‖
          ≤ 1 / (Nat.choose (n - 1) m : ℝ) * ((Nat.choose (n - 2) m : ℝ) * M' ^ m) := by gcongr
        _ ≤ 1 / (Nat.choose (n - 1) m : ℝ) * ((Nat.choose (n - 1) m : ℝ) * M' ^ m) := by gcongr
        _ = M' ^ m := by field_simp [ne_of_gt hch_pos]
        _ ≤ ρ ^ (m - 2) * S := hpow
    calc ‖R3‖
        ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m),
            ‖((-1 : ℂ) ^ m / (Nat.choose (n - 1) m : ℂ)) * elemSym (n - 2) δ m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), ρ ^ (m - 2) * S :=
            Finset.sum_le_sum hterm_R3
      _ ≤ ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (ρ * (1 / 2 : ℝ) ^ (m - 3)) * S := by
            apply Finset.sum_le_sum
            intro m hm
            have hm3 : 3 ≤ m := (Finset.mem_filter.mp hm).2
            have hm_eq : m - 2 = (m - 3) + 1 := by omega
            rw [hm_eq, pow_succ]
            have h1 : ρ ^ (m - 3) ≤ (1 / 2 : ℝ) ^ (m - 3) := pow_le_pow_left₀ (le_of_lt hρ_pos) hρ_half _
            have h2 : ρ ^ (m - 3) * ρ ≤ (1 / 2 : ℝ) ^ (m - 3) * ρ :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hρ_pos)
            have h3 : ρ ^ (m - 3) * ρ * S ≤ ((1 / 2 : ℝ) ^ (m - 3) * ρ) * S :=
              mul_le_mul_of_nonneg_right h2 hS_nonneg
            linarith only [h3]
      _ ≤ 2 * ρ * S := by
            have hsub : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (ρ * (1 / 2 : ℝ) ^ (m - 3)) * S =
                ρ * S * ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            rw [hsub]
            have hgeom : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) ≤ 2 := by
              have hbij : ∑ m ∈ (Finset.range (n - 1)).filter (fun m => 3 ≤ m), (1 / 2 : ℝ) ^ (m - 3) =
                    ∑ j ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_nbij (fun m => m - 3) ?_ ?_ ?_ ?_
                · intro m hm
                  simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
                · intro m1 hm1 m2 hm2 heq
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm1 hm2
                  dsimp only at heq; omega
                · intro j hj
                  refine ⟨j + 3, ?_, by dsimp only; omega⟩
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
                · intro _ _; rfl
              rw [hbij, geom_sum_eq (by norm_num)]
              have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 4) := by positivity
              have heq : ((1 / 2 : ℝ) ^ (n - 4) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n - 4) := by ring
              linarith only [hpos, heq]
            have hρS : 0 ≤ ρ * S := mul_nonneg (le_of_lt hρ_pos) hS_nonneg
            nlinarith only [hgeom, hρS]
  -- Assemble ‖1 + A + B + R3‖^2 ≥ 1 + Q(x,y) + error ≥ 1 + Q(x,y)/2!
  set Q : ℝ := (2 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (-x k)) -
      (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
      (1 / ((n - 1 : ℕ) : ℝ) ^ 2) * (∑ k, y k) ^ 2
  have hQ_lb := universal_local_quadratic_lower_bound hn x y hdisk_xy
  have hQ_S : (1 / (n : ℝ) ^ 2) * S ≤ Q := by
    have h1le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
    have h2le : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 2)
    have hc1 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [h1_pos, h1le]
      have hmul : ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul hsq h2le (le_of_lt h2_pos) (sq_nonneg _)
      linarith only [hmul]
    have hc2 : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) h1_pos]
      nlinarith only [hn3, h1le]
    rw [hS_xy]
    have hxnn : 0 ≤ ∑ k, (x k) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hynn : 0 ≤ ∑ k, (y k) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hc1 hynn
    have h2 := mul_le_mul_of_nonneg_right hc2 hxnn
    linarith only [hQ_lb, h1, h2]
  have hZ_norm_sq : ‖(n : ℂ) * P1Form n w‖ ^ 2 =
      1 + 2 * A.re + A.re ^ 2 + A.im ^ 2 + 2 * B.re + 2 * R3.re +
      2 * (A.re * (B + R3).re + A.im * (B + R3).im) + ‖B + R3‖ ^ 2 := by
    rw [hZ_eq]
    have h1 : ‖1 + A + B + R3‖ ^ 2 = (1 + A + (B + R3)).re ^ 2 + (1 + A + (B + R3)).im ^ 2 := by
      rw [show 1 + A + B + R3 = 1 + A + (B + R3) by ring, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖B + R3‖ ^ 2 = (B + R3).re ^ 2 + (B + R3).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, h2]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hQ_match : Q ≤ 2 * A.re + A.im ^ 2 + 2 * B.re := by
    rw [hAre, hAim, hBre]
    dsimp [Q]
    have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := mul_pos h1_pos h2_pos
    have hx_term : 0 ≤ (2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ))) *
        ((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) :=
      mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden_pos)) hx_cross_nn
    have hid : 2 * (1 / ((n - 1 : ℕ) : ℝ) * ∑ k, -x k) + (-(1 / ((n - 1 : ℕ) : ℝ)) * ∑ k, y k) ^ 2 +
        2 * (1 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) *
          (((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) - ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2))) -
        (2 / ((n - 1 : ℕ) : ℝ) * ∑ k, -x k -
          2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ((∑ k, y k) ^ 2 - ∑ k, (y k) ^ 2) +
          1 / ((n - 1 : ℕ) : ℝ) ^ 2 * (∑ k, y k) ^ 2) =
        2 / (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) * ((∑ k, x k) ^ 2 - ∑ k, (x k) ^ 2) := by ring
    linarith only [hx_term, hid]
  have hR3_re : -(2 * ρ * S) ≤ R3.re := by
    have h1 := le_trans (Complex.abs_re_le_norm R3) hR3_norm
    linarith only [(abs_le.mp h1).1]
  have hcross : -(2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S)) ≤
      2 * (A.re * (B + R3).re + A.im * (B + R3).im) := by
    have hre_eq : (A * starRingEnd ℂ (B + R3)).re = A.re * (B + R3).re + A.im * (B + R3).im := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hprod : |A.re * (B + R3).re + A.im * (B + R3).im| ≤ ‖A‖ * ‖B + R3‖ := by
      rw [← hre_eq]
      calc |(A * starRingEnd ℂ (B + R3)).re| ≤ ‖A * starRingEnd ℂ (B + R3)‖ := Complex.abs_re_le_norm _
        _ = ‖A‖ * ‖B + R3‖ := by rw [norm_mul, Complex.norm_conj]
    have hBR : ‖B + R3‖ ≤ (n : ℝ) * S + 2 * ρ * S :=
      le_trans (norm_add_le B R3) (add_le_add hB_norm hR3_norm)
    have hmul : ‖A‖ * ‖B + R3‖ ≤ (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) :=
      mul_le_mul hA_norm hBR (norm_nonneg _) (by positivity)
    linarith only [(abs_le.mp (le_trans hprod hmul)).1]
  -- Show total error magnitude ≤ (1 / (2 * n^2)) * S ≤ Q / 2
  have herr_le : 4 * ρ * S + 2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) ≤ (1 / (2 * (n : ℝ) ^ 2)) * S := by
    have hcoef : 4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
      have h1 : 4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ) ≤ 4 * (n : ℝ) ^ 2 * ρ := by
        have hstep : 4 + 2 * (n : ℝ) * ((n : ℝ) + 2 * ρ) ≤ 4 * (n : ℝ) ^ 2 := by
          nlinarith only [hρ_pos, hρ_half, hn3]
        nlinarith only [hstep, hρ_pos]
      have h2 : 4 * (n : ℝ) ^ 2 * ρ = 1 / (2 * (n : ℝ) ^ 2) := by
        dsimp [ρ]; field_simp [ne_of_gt hn_pos]; ring
      linarith only [h1, h2]
    have hfac : 4 * ρ * S + 2 * (n : ℝ) * ρ * ((n : ℝ) * S + 2 * ρ * S) =
        (4 * ρ + 2 * (n : ℝ) * ρ * ((n : ℝ) + 2 * ρ)) * S := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hcoef hS_nonneg
  have hQ_half : Q / 2 ≤ ‖(n : ℂ) * P1Form n w‖ ^ 2 - 1 := by
    rw [hZ_norm_sq]
    have hnn1 : 0 ≤ A.re ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖B + R3‖ ^ 2 := sq_nonneg _
    have hQ_S_half : (1 / (2 * (n : ℝ) ^ 2)) * S ≤ Q / 2 := by
      have hhalf : (1 / (2 * (n : ℝ) ^ 2)) * S = ((1 / (n : ℝ) ^ 2) * S) / 2 := by ring
      linarith only [hQ_S, hhalf]
    linarith only [hQ_match, hR3_re, hcross, herr_le, hQ_S_half, hnn1, hnn2]
  have hsum_x : (∑ k, ((w k).re - 1) ^ 2) = ∑ k, (x k) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by rw [hx_eq k])
  have hsum_y : (∑ k, (w k).im ^ 2) = ∑ k, (y k) ^ 2 :=
    Finset.sum_congr rfl (fun k _ => by rw [hy_eq k])
  rw [hsum_x, hsum_y]
  have hhalve :
      ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, (x k) ^ 2) =
      (((n : ℝ) / (((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (y k) ^ 2) +
        (1 / ((n - 1 : ℕ) : ℝ)) * (∑ k, (x k) ^ 2)) / 2 := by ring
  linarith only [hQ_half, hQ_lb, hhalve]

/-- Strict-inequality corollary of `dual_smale_strict_local_minimum`:
    for every `n ≥ 3` and every `w ≠ (1, ..., 1)` in the closed unit polydisk within radius
    `1 / (8 * n^4)` of `(1, ..., 1)`, we have strictly `1 / n < ‖P1Form n w‖`. -/
theorem dual_smale_strict_local_minimum_strict {n : ℕ} (hn : 3 ≤ n) (w : Fin (n - 2) → ℂ)
    (hdisk : ∀ k : Fin (n - 2), ‖w k‖ ≤ 1)
    (hradius : ∀ k : Fin (n - 2), ‖w k - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4))
    (hne : ∃ k : Fin (n - 2), w k ≠ 1) :
    1 / (n : ℝ) < ‖P1Form n w‖ := by
  have hlb := dual_smale_strict_local_minimum hn w hdisk hradius
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
  rcases hne with ⟨k0, hk0⟩
  have hpos_term :
      0 < ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (w k).im ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, ((w k).re - 1) ^ 2) := by
    have hre_or_im : (w k0).re - 1 ≠ 0 ∨ (w k0).im ≠ 0 := by
      by_contra h
      push Not at h
      apply hk0
      apply Complex.ext
      · simp [sub_eq_zero.mp h.1]
      · simp [h.2]
    have hsum_re_nn : 0 ≤ ∑ k, ((w k).re - 1) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum_im_nn : 0 ≤ ∑ k, (w k).im ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hc1 : 0 < (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ)) := by positivity
    have hc2 : 0 < 1 / (2 * ((n - 1 : ℕ) : ℝ)) := by positivity
    rcases hre_or_im with hre | him
    · have h1 : 0 < ((w k0).re - 1) ^ 2 := sq_pos_of_ne_zero hre
      have h2 : ((w k0).re - 1) ^ 2 ≤ ∑ k, ((w k).re - 1) ^ 2 :=
        Finset.single_le_sum (f := fun k => ((w k).re - 1) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
      nlinarith only [h1, h2, hsum_im_nn, hc1, hc2]
    · have h1 : 0 < (w k0).im ^ 2 := sq_pos_of_ne_zero him
      have h2 : (w k0).im ^ 2 ≤ ∑ k, (w k).im ^ 2 :=
        Finset.single_le_sum (f := fun k => (w k).im ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
      nlinarith only [h1, h2, hsum_re_nn, hc1, hc2]
  have hgt1 : 1 < ‖(n : ℂ) * P1Form n w‖ ^ 2 := by linarith
  have hgt_lin : 1 < ‖(n : ℂ) * P1Form n w‖ := by nlinarith [norm_nonneg ((n : ℂ) * P1Form n w)]
  rw [norm_mul, Complex.norm_natCast] at hgt_lin
  rw [div_lt_iff₀ hn_pos]
  linarith

end DualSmaleN10
