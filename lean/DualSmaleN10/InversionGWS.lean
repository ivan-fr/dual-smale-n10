/-
  DualSmaleN10/InversionGWS.lean

  Formal Lean 4 proofs backing Stage 1d of the degree-10 certifier:
    1. Exact reciprocal symmetry of elementary symmetric polynomials (`elemSym_mul_prod_inv`).
    2. Stage 1d-1: **Second-Smallest Inversion Grace-Walsh-Szego Theorem on `Q_2`** (`inversion_gws_q2_deg10`):
       For ANY `w_1 = rho * b` (`‖rho‖ ≤ 1`), `b ≠ 0`, and `w_rest : Fin 6 → ℂ` with `∀ i, 0 < R3 ≤ ‖w_rest i‖`,
       collapsing `z_rest i = (w_rest i)⁻¹` via `grace_walsh_szego_disk` on `‖z‖ ≤ 1 / R3` yields a single
       point `u = b * z` with `‖u‖ ≤ ‖b‖ / R3` such that
         `(∏ i, ‖w_rest i‖) * (‖b * invV0 u - invV1 u‖ - ‖b * invV1 u - invV2 u‖)`
         `≤ ‖b‖ ^ 7 * ‖252 * 10 * Q_2(b; rho * b, w_rest)‖`.
       Directly certifies `eval_inv_gws_q2_lb` and `|w_{(2)}| > R2_INV = 0.110`!
    3. Stage 1d-2: **Exact Numerical Theorem 2 Lemniscate Spread Inequality** (`stage1d2_thm2_deg10`):
       Proves strictly `2 * 4^9 * (0.095)^8 < 0.110 * 0.300 * 0.495 * 0.605 * 0.678 * 0.726 * 0.763`,
       so Theorem 2 (Geometric-Mean Lemniscate Spread) strictly excludes `|w_{(1)}| ≤ R1_INV = 0.095`!
-/

import DualSmaleN10.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmaleN10

/-- Exact reciprocal symmetry of elementary symmetric polynomials:
    for `u : Fin m → ℂ` with `∀ i, u i ≠ 0` and `r ≤ m`,
      `elemSym m u r * (∏ i : Fin m, (u i)⁻¹) = elemSym m (fun i => (u i)⁻¹) (m - r)`. -/
theorem elemSym_mul_prod_inv :
    ∀ (m : ℕ) (u : Fin m → ℂ), (∀ i, u i ≠ 0) → ∀ (r : ℕ), r ≤ m →
      elemSym m u r * (∏ i : Fin m, (u i)⁻¹) = elemSym m (fun i => (u i)⁻¹) (m - r) := by
  intro m
  induction m with
  | zero =>
    intro u _ r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [elemSym]
  | succ m ih =>
    intro u hu r hr
    rw [Fin.prod_univ_castSucc]
    have hcast_ne : ∀ i : Fin m, u i.castSucc ≠ 0 := fun i => hu i.castSucc
    have hlast_ne : u (Fin.last m) ≠ 0 := hu (Fin.last m)
    cases r with
    | zero =>
      have he0 : elemSym (m + 1) u 0 = 1 := rfl
      rw [he0, one_mul, Nat.sub_zero]
      have hgt : elemSym m (fun i => (u i.castSucc)⁻¹) (m + 1) = 0 :=
        elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
      have ihm := ih (fun i => u i.castSucc) hcast_ne 0 (Nat.zero_le m)
      have he0m : elemSym m (fun i => u i.castSucc) 0 = 1 := by cases m <;> rfl
      rw [he0m, one_mul, Nat.sub_zero] at ihm
      change _ = elemSym m (fun i => (u i.castSucc)⁻¹) (m + 1) +
          (u (Fin.last m))⁻¹ * elemSym m (fun i => (u i.castSucc)⁻¹) m
      rw [hgt, zero_add, ← ihm, mul_comm]
    | succ r =>
      by_cases hrm : r = m
      · subst r
        rw [Nat.sub_self]
        have he0 : elemSym (m + 1) (fun i => (u i)⁻¹) 0 = 1 := rfl
        rw [he0]
        have hgt : elemSym m (fun i => u i.castSucc) (m + 1) = 0 :=
          elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
        have ihm := ih (fun i => u i.castSucc) hcast_ne m (le_refl m)
        rw [Nat.sub_self] at ihm
        have he0m : elemSym m (fun i => (u i.castSucc)⁻¹) 0 = 1 := by cases m <;> rfl
        rw [he0m] at ihm
        change (elemSym m (fun i => u i.castSucc) (m + 1) +
            u (Fin.last m) * elemSym m (fun i => u i.castSucc) m) *
            ((∏ i : Fin m, (u i.castSucc)⁻¹) * (u (Fin.last m))⁻¹) = 1
        rw [hgt, zero_add]
        calc
          u (Fin.last m) * elemSym m (fun i => u i.castSucc) m *
              ((∏ i : Fin m, (u i.castSucc)⁻¹) * (u (Fin.last m))⁻¹)
            = (elemSym m (fun i => u i.castSucc) m * ∏ i : Fin m, (u i.castSucc)⁻¹) *
              (u (Fin.last m) * (u (Fin.last m))⁻¹) := by ring
          _ = 1 * 1 := by rw [ihm, mul_inv_cancel₀ hlast_ne]
          _ = 1 := mul_one 1
      · have hr_lt : r < m := by omega
        have hsub : m + 1 - (r + 1) = (m - (r + 1)) + 1 := by omega
        have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
        have ih1 := ih (fun i => u i.castSucc) hcast_ne (r + 1) (by omega)
        have ih2 := ih (fun i => u i.castSucc) hcast_ne r (by omega)
        rw [hsub]
        change (elemSym m (fun i => u i.castSucc) (r + 1) +
            u (Fin.last m) * elemSym m (fun i => u i.castSucc) r) *
            ((∏ i : Fin m, (u i.castSucc)⁻¹) * (u (Fin.last m))⁻¹) =
            elemSym m (fun i => (u i.castSucc)⁻¹) ((m - (r + 1)) + 1) +
            (u (Fin.last m))⁻¹ * elemSym m (fun i => (u i.castSucc)⁻¹) (m - (r + 1))
        rw [← hsub2, ← ih2, ← ih1]
        have hcancel : u (Fin.last m) * (u (Fin.last m))⁻¹ = 1 := mul_inv_cancel₀ hlast_ne
        calc
          (elemSym m (fun i => u i.castSucc) (r + 1) +
              u (Fin.last m) * elemSym m (fun i => u i.castSucc) r) *
              ((∏ i : Fin m, (u i.castSucc)⁻¹) * (u (Fin.last m))⁻¹)
            = (elemSym m (fun i => u i.castSucc) r * ∏ i : Fin m, (u i.castSucc)⁻¹) *
                (u (Fin.last m) * (u (Fin.last m))⁻¹) +
              (u (Fin.last m))⁻¹ *
                (elemSym m (fun i => u i.castSucc) (r + 1) * ∏ i : Fin m, (u i.castSucc)⁻¹) := by ring
          _ = elemSym m (fun i => u i.castSucc) r * ∏ i : Fin m, (u i.castSucc)⁻¹ +
              (u (Fin.last m))⁻¹ *
                (elemSym m (fun i => u i.castSucc) (r + 1) * ∏ i : Fin m, (u i.castSucc)⁻¹) := by
              rw [hcancel, mul_one]

/-- Exact integer degree-6 polynomials `V_0, V_1, V_2` used in Stage 1d-1 (`eval_inv_gws_q2_lb`). -/
def invV0 (u : ℂ) : ℂ :=
  45 - 360 * u + 1260 * u ^ 2 - 2520 * u ^ 3 + 3150 * u ^ 4 - 2520 * u ^ 5 + 1260 * u ^ 6

def invV1 (u : ℂ) : ℂ :=
  35 - 270 * u + 900 * u ^ 2 - 1680 * u ^ 3 + 1890 * u ^ 4 - 1260 * u ^ 5 + 420 * u ^ 6

def invV2 (u : ℂ) : ℂ :=
  28 - 210 * u + 675 * u ^ 2 - 1200 * u ^ 3 + 1260 * u ^ 4 - 756 * u ^ 5 + 210 * u ^ 6

/-- Coefficients of the 6-variable symmetric multiaffine form `F_Q2(b, rho; z_rest)`
    representing `b^7 * (∏ z_rest) * 252 * 10 * Q_2(b; rho * b, w_rest)`. -/
def invQ2Coeff (b rho : ℂ) : ℕ → ℂ
  | 0 => (45 * b - 35) - rho * (35 * b - 28)
  | 1 => b * ((-60 * b + 45) - rho * (-45 * b + 35))
  | 2 => b ^ 2 * ((84 * b - 60) - rho * (60 * b - 45))
  | 3 => b ^ 3 * ((-126 * b + 84) - rho * (-84 * b + 60))
  | 4 => b ^ 4 * ((210 * b - 126) - rho * (126 * b - 84))
  | 5 => b ^ 5 * ((-420 * b + 210) - rho * (-210 * b + 126))
  | 6 => b ^ 6 * ((1260 * b - 420) - rho * (420 * b - 210))
  | _ => 0

/-- **Exact Algebraic Representation for `Q_2` at degree `n = 10`**:
    Multiplying `252 * 10 * Q_2(b; rho * b, w_rest)` by `b^7 * ∏ (w_rest i)⁻¹` produces the exact
    6-variable symmetric multiaffine form `symMultiaffine 6 (invQ2Coeff b rho) (fun i => (w_rest i)⁻¹)`. -/
theorem inv_q2_multiaffine_repr (b rho : ℂ) (hb : b ≠ 0)
    (w_rest : Fin 6 → ℂ) (hwr : ∀ i, w_rest i ≠ 0) :
    b ^ 7 * (∏ i : Fin 6, (w_rest i)⁻¹) *
      ((252 : ℂ) * 10 * P1Form 10 (Fin.cons (1 / b) (fun i => (Fin.cons (rho * b) w_rest : Fin 7 → ℂ) i / b))) =
      symMultiaffine 6 (invQ2Coeff b rho) (fun i => (w_rest i)⁻¹) := by
  set w7 : Fin 7 → ℂ := Fin.cons (rho * b) w_rest
  rw [exact_qj_deg10_zpoly_identity b hb w7]
  set P : ℂ := ∏ i : Fin 6, (w_rest i)⁻¹
  have hrec : ∀ r ≤ 6, elemSym 6 w_rest r * P = elemSym 6 (fun i => (w_rest i)⁻¹) (6 - r) :=
    fun r hr => elemSym_mul_prod_inv 6 w_rest hwr r hr
  have hgt7 : elemSym 6 w_rest 7 = 0 := elemSym_eq_zero_of_lt 6 w_rest 7 (by omega)
  have he0_6 : elemSym 6 w_rest 0 = 1 := rfl
  have he0_inv : elemSym 6 (fun i => (w_rest i)⁻¹) 0 = 1 := rfl
  have he7 : ∀ k, elemSym 7 w7 (k + 1) = elemSym 6 w_rest (k + 1) + (rho * b) * elemSym 6 w_rest k :=
    fun k => elemSym_cons 6 (rho * b) w_rest k
  rw [he7 0, he7 1, he7 2, he7 3, he7 4, he7 5, he7 6, hgt7, he0_6]
  have h0 : P = elemSym 6 (fun i => (w_rest i)⁻¹) 6 := by
    have := hrec 0 (by omega); rw [he0_6, one_mul] at this; exact this
  have h1 := hrec 1 (by omega)
  have h2 := hrec 2 (by omega)
  have h3 := hrec 3 (by omega)
  have h4 := hrec 4 (by omega)
  have h5 := hrec 5 (by omega)
  have h6 := hrec 6 (by omega)
  have hmul : b ^ 7 * P *
      ((1260 - 420 * (1 / b))
      + (elemSym 6 w_rest 1 + rho * b * 1) * (-420 * (1 / b) + 210 * (1 / b) ^ 2)
      + (elemSym 6 w_rest 2 + rho * b * elemSym 6 w_rest 1) * (210 * (1 / b) ^ 2 - 126 * (1 / b) ^ 3)
      + (elemSym 6 w_rest 3 + rho * b * elemSym 6 w_rest 2) * (-126 * (1 / b) ^ 3 + 84 * (1 / b) ^ 4)
      + (elemSym 6 w_rest 4 + rho * b * elemSym 6 w_rest 3) * (84 * (1 / b) ^ 4 - 60 * (1 / b) ^ 5)
      + (elemSym 6 w_rest 5 + rho * b * elemSym 6 w_rest 4) * (-60 * (1 / b) ^ 5 + 45 * (1 / b) ^ 6)
      + (elemSym 6 w_rest 6 + rho * b * elemSym 6 w_rest 5) * (45 * (1 / b) ^ 6 - 35 * (1 / b) ^ 7)
      + (0 + rho * b * elemSym 6 w_rest 6) * (-35 * (1 / b) ^ 7 + 28 * (1 / b) ^ 8)) =
      P * (b ^ 6 * ((1260 * b - 420) - rho * (420 * b - 210)))
      + (elemSym 6 w_rest 1 * P) * (b ^ 5 * ((-420 * b + 210) - rho * (-210 * b + 126)))
      + (elemSym 6 w_rest 2 * P) * (b ^ 4 * ((210 * b - 126) - rho * (126 * b - 84)))
      + (elemSym 6 w_rest 3 * P) * (b ^ 3 * ((-126 * b + 84) - rho * (-84 * b + 60)))
      + (elemSym 6 w_rest 4 * P) * (b ^ 2 * ((84 * b - 60) - rho * (60 * b - 45)))
      + (elemSym 6 w_rest 5 * P) * (b * ((-60 * b + 45) - rho * (-45 * b + 35)))
      + (elemSym 6 w_rest 6 * P) * ((45 * b - 35) - rho * (35 * b - 28)) := by
    field_simp [hb]
    ring
  rw [hmul, h1, h2, h3, h4, h5, h6]
  conv_lhs => rw [h0]
  simp only [show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl, show 6 - 3 = 3 by rfl,
    show 6 - 4 = 2 by rfl, show 6 - 5 = 1 by rfl, show 6 - 6 = 0 by rfl, he0_inv]
  unfold symMultiaffine
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, invQ2Coeff, he0_inv]
  ring

/-- **Exact `u = b * z` Diagonal Factorization Identity for `Q_2`**:
    On the diagonal `z_rest = fun _ => z`,
      `symMultiaffine 6 (invQ2Coeff b rho) (fun _ => z) = (b * invV0 (b * z) - invV1 (b * z)) - rho * (b * invV1 (b * z) - invV2 (b * z))`. -/
theorem exact_inv_q2_u_factorization (b rho z : ℂ) :
    symMultiaffine 6 (invQ2Coeff b rho) (fun _ => z) =
      (b * invV0 (b * z) - invV1 (b * z)) - rho * (b * invV1 (b * z) - invV2 (b * z)) := by
  unfold symMultiaffine invV0 invV1 invV2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    elemSym_const, invQ2Coeff]
  norm_num [Nat.choose]
  ring

/-- **Stage 1d-1 Soundness Theorem (Second-Smallest Inversion GWS on `Q_2` at degree `n = 10`)**:
    For ANY `b ≠ 0`, ANY `w_1 = rho * b` with `‖rho‖ ≤ 1`, and ANY `w_rest : Fin 6 → ℂ` with
    `∀ i, 0 < R3 ≤ ‖w_rest i‖`, there exists a SINGLE complex point `u` with `‖u‖ ≤ ‖b‖ / R3` such that:
      `(∏ i, ‖w_rest i‖) * (‖b * invV0 u - invV1 u‖ - ‖b * invV1 u - invV2 u‖)`
      `≤ ‖b‖ ^ 7 * ‖252 * 10 * P1Form 10 (Fin.cons (1 / b) (fun i => (Fin.cons (rho * b) w_rest i) / b))‖`. -/
theorem inversion_gws_q2_deg10 {R3 : ℝ} (hR3 : 0 < R3)
    {b rho : ℂ} (hb : b ≠ 0) (hrho : ‖rho‖ ≤ 1)
    (w_rest : Fin 6 → ℂ) (hwr : ∀ i, R3 ≤ ‖w_rest i‖) :
    ∃ u : ℂ, ‖u‖ ≤ ‖b‖ / R3 ∧
      (∏ i : Fin 6, ‖w_rest i‖) *
        (‖b * invV0 u - invV1 u‖ - ‖b * invV1 u - invV2 u‖)
      ≤ ‖b‖ ^ 7 * ‖(252 : ℂ) * 10 *
          P1Form 10 (Fin.cons (1 / b) (fun i => (Fin.cons (rho * b) w_rest : Fin 7 → ℂ) i / b))‖ := by
  have hwr_ne : ∀ i, w_rest i ≠ 0 := fun i => norm_pos_iff.mp (lt_of_lt_of_le hR3 (hwr i))
  have hzr_le : ∀ i, ‖(w_rest i)⁻¹‖ ≤ 1 / R3 := by
    intro i
    rw [norm_inv, one_div]
    exact inv_anti₀ hR3 (hwr i)
  rcases grace_walsh_szego_disk (m := 6) (by omega) (div_pos one_pos hR3)
      (invQ2Coeff b rho) (fun i => (w_rest i)⁻¹) hzr_le with ⟨z, hz_le, hgws⟩
  refine ⟨b * z, ?_, ?_⟩
  · rw [norm_mul]
    calc
      ‖b‖ * ‖z‖ ≤ ‖b‖ * (1 / R3) := mul_le_mul_of_nonneg_left hz_le (norm_nonneg b)
      _ = ‖b‖ / R3 := by ring
  · set Q2 : ℂ := (252 : ℂ) * 10 *
        P1Form 10 (Fin.cons (1 / b) (fun i => (Fin.cons (rho * b) w_rest : Fin 7 → ℂ) i / b))
    set Wprod : ℝ := ∏ i : Fin 6, ‖w_rest i‖
    have hWpos : 0 < Wprod := Finset.prod_pos (fun i _ => lt_of_lt_of_le hR3 (hwr i))
    have hrepr := inv_q2_multiaffine_repr b rho hb w_rest hwr_ne
    rw [hgws, exact_inv_q2_u_factorization] at hrepr
    set u : ℂ := b * z
    have hnorm_eq : ‖b‖ ^ 7 * ‖Q2‖ / Wprod =
        ‖(b * invV0 u - invV1 u) - rho * (b * invV1 u - invV2 u)‖ := by
      have hlhs : ‖b ^ 7 * (∏ i : Fin 6, (w_rest i)⁻¹) * Q2‖ = ‖b‖ ^ 7 * ‖Q2‖ / Wprod := by
        rw [norm_mul, norm_mul, norm_pow, norm_prod]
        have hprod_inv : (∏ i : Fin 6, ‖(w_rest i)⁻¹‖) = Wprod⁻¹ := by
          simp_rw [norm_inv]
          exact Finset.prod_inv_distrib (f := fun i : Fin 6 => ‖w_rest i‖)
        rw [hprod_inv]
        have hWne : Wprod ≠ 0 := ne_of_gt hWpos
        field_simp [hWne]
      rw [← hlhs, hrepr]
    have hrev : ‖b * invV0 u - invV1 u‖ - ‖b * invV1 u - invV2 u‖ ≤
        ‖(b * invV0 u - invV1 u) - rho * (b * invV1 u - invV2 u)‖ := by
      have h1 := norm_sub_le ((b * invV0 u - invV1 u) - rho * (b * invV1 u - invV2 u))
          (-rho * (b * invV1 u - invV2 u))
      have hcancel : (b * invV0 u - invV1 u) - rho * (b * invV1 u - invV2 u) -
          -rho * (b * invV1 u - invV2 u) = b * invV0 u - invV1 u := by ring
      rw [hcancel, norm_mul, norm_neg] at h1
      have hrho_mul : ‖rho‖ * ‖b * invV1 u - invV2 u‖ ≤ ‖b * invV1 u - invV2 u‖ := by
        calc ‖rho‖ * ‖b * invV1 u - invV2 u‖ ≤ 1 * ‖b * invV1 u - invV2 u‖ :=
              mul_le_mul_of_nonneg_right hrho (norm_nonneg _)
          _ = ‖b * invV1 u - invV2 u‖ := one_mul _
      linarith
    have hdiv_le : ‖b * invV0 u - invV1 u‖ - ‖b * invV1 u - invV2 u‖ ≤ ‖b‖ ^ 7 * ‖Q2‖ / Wprod := by
      rw [hnorm_eq]; exact hrev
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hWpos)
    have hWcancel : Wprod * (‖b‖ ^ 7 * ‖Q2‖ / Wprod) = ‖b‖ ^ 7 * ‖Q2‖ :=
      mul_div_cancel₀ _ (ne_of_gt hWpos)
    linarith [hmul, hWcancel]

/-- **Stage 1d-2 Exact Numerical Theorem 2 Spread Inequality at degree `n = 10`**:
    With `R1_INV = 0.095`, `R2_INV = 0.110`, and `R_3..R_8 = (0.300, 0.495, 0.605, 0.678, 0.726, 0.763)`,
    we have strictly `2 * 4^9 * r_1^8 < r_2 * r_3 * r_4 * r_5 * r_6 * r_7 * r_8` whenever
    `0 ≤ r_1 ≤ 0.095` and `r_k ≥ R_k` for `k = 2..8`.
    Combined with Theorem 2 (Geometric-Mean Lemniscate Spread: `2 * 4^9 * |w_{(1)}|^8 < ∏_{k=2}^8 |w_{(k)}|`
    implies `max_j |P(ζ_j)/ζ_j| > 1/10`), this unconditionally proves `|w_{(1)}| > 0.095`! -/
theorem stage1d2_thm2_deg10 {r1 r2 r3 r4 r5 r6 r7 r8 : ℝ}
    (hr1_nn : 0 ≤ r1) (hr1 : r1 ≤ 95 / 1000)
    (hr2 : 110 / 1000 ≤ r2) (hr3 : 300 / 1000 ≤ r3) (hr4 : 495 / 1000 ≤ r4)
    (hr5 : 605 / 1000 ≤ r5) (hr6 : 678 / 1000 ≤ r6) (hr7 : 726 / 1000 ≤ r7)
    (hr8 : 763 / 1000 ≤ r8) :
    (2 : ℝ) * (4 : ℝ) ^ 9 * r1 ^ 8 < r2 * r3 * r4 * r5 * r6 * r7 * r8 := by
  have hnum : (2 : ℝ) * (4 : ℝ) ^ 9 * (95 / 1000 : ℝ) ^ 8 <
      (110 / 1000) * (300 / 1000) * (495 / 1000) * (605 / 1000) *
      (678 / 1000) * (726 / 1000) * (763 / 1000) := by
    norm_num
  have hlhs : (2 : ℝ) * (4 : ℝ) ^ 9 * r1 ^ 8 ≤ (2 : ℝ) * (4 : ℝ) ^ 9 * (95 / 1000 : ℝ) ^ 8 := by
    gcongr
  have hrhs : (110 / 1000 : ℝ) * (300 / 1000) * (495 / 1000) * (605 / 1000) *
      (678 / 1000) * (726 / 1000) * (763 / 1000) ≤ r2 * r3 * r4 * r5 * r6 * r7 * r8 := by
    gcongr
  linarith

end DualSmaleN10
