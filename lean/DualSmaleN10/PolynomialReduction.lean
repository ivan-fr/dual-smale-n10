/-
  DualSmaleN10/PolynomialReduction.lean

  Exact algebraic formulation of the Dual Smale Mean Value Conjecture and exact
  integer-coefficient identities for degree n = 10:
    lcm(2, 6, 12, 20, 30, 42, 56, 72, 90) = 2520 = 252 * 10
    252 * 10 * P(1) = 1260 - 420 e_1 + 210 e_2 - 126 e_3 + 84 e_4 - 60 e_5 + 45 e_6 - 35 e_7 + 28 e_8
    252 * 10 * G_10(w) = 1260 - 3360 w + 5880 w^2 - 7056 w^3 + 5880 w^4 - 3360 w^5 + 1260 w^6 - 280 w^7 + 28 w^8
    252 * 10 * H_10^(2)(a, b, v) = A(v) + (a + b) B(v) + a*b C(v)
    252 * 10 * P(zeta_j) / zeta_j = sum_{r=0}^7 e_r(w_{-j}) * B_r(1 / w_j)
    252 * 10 * Q_diag(x, u) = P_0(u) + x * P_1(u)   (x = 1 / a, Stage 1a-Q SafeQBoxes)
-/

import DualSmaleN10.GraceWalshSzego

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleN10

private lemma eval_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  change (Polynomial.evalRingHom z) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom z) (f i)
  exact map_sum (Polynomial.evalRingHom z) f s

/-- Normalized critical-point divided difference `P(zeta_j) / zeta_j` expressed purely
    in terms of the inverse critical points `w : Fin (n - 1) → ℂ` (`w_k = 1 / zeta_k`). -/
noncomputable def dualSmaleQuotient (n : ℕ) (w : Fin (n - 1) → ℂ) (j : Fin (n - 1)) : ℂ :=
  ∑ m ∈ Finset.range n, ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) (fun k => w k / w j) m

/-- Polynomial `P_w(z) = ∑_{m=0}^{n-1} (-1)^m e_m(w) z^{m+1} / (m + 1)`. -/
noncomputable def polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) : ℂ[X] :=
  ∑ m ∈ Finset.range n, C (((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * elemSym (n - 1) w m) * X ^ (m + 1)

theorem polyFromInvCrits_eval_zero (n : ℕ) (w : Fin (n - 1) → ℂ) :
    (polyFromInvCrits n w).eval 0 = 0 := by
  unfold polyFromInvCrits
  rw [eval_finset_sum_c]
  apply Finset.sum_eq_zero
  intro m _
  simp

theorem derivative_polyFromInvCrits (n : ℕ) (w : Fin (n - 1) → ℂ) :
    derivative (polyFromInvCrits n w) =
      ∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m := by
  unfold polyFromInvCrits
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  congr 2
  field_simp [hm]

theorem derivative_polyFromInvCrits_eval_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ) :
    (derivative (polyFromInvCrits n w)).eval 0 = 1 := by
  rw [derivative_polyFromInvCrits, eval_finset_sum_c]
  cases n with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k,
        (C ((-1 : ℂ) ^ (x + 1) * elemSym (k + 1 - 1) w (x + 1)) * X ^ (x + 1)).eval 0 = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp
    rw [hrest, zero_add]
    have he0 : elemSym (k + 1 - 1) w 0 = 1 := by cases k <;> rfl
    simp [eval_C]
    exact he0

lemma elemSym_eq_zero_of_lt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
  intro n
  induction n with
  | zero => intro v k hk; cases k with | zero => omega | succ k => simp [elemSym]
  | succ n ihn =>
    intro v k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSym]
      rw [ihn _ (k + 1) (by omega), ihn _ k (by omega), mul_zero, add_zero]

lemma elemSym_cons (m : ℕ) (x : ℂ) (u : Fin m → ℂ) (k : ℕ) :
    elemSym (m + 1) (Fin.cons x u) (k + 1) = elemSym m u (k + 1) + x * elemSym m u k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [elemSym]
    | succ k => simp [elemSym]
  | succ m ih =>
    have hcast : (fun i : Fin (m + 1) => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) =
        (Fin.cons x (fun i : Fin m => u i.castSucc) : Fin (m + 1) → ℂ) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rfl
      · rfl
    have hlast : (Fin.cons x u : Fin (m + 2) → ℂ) (Fin.last (m + 1)) = u (Fin.last m) := rfl
    change elemSym (m + 1) (fun i => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) (k + 1) +
        (Fin.cons x u : Fin (m + 2) → ℂ) (Fin.last (m + 1)) *
        elemSym (m + 1) (fun i => (Fin.cons x u : Fin (m + 2) → ℂ) i.castSucc) k = _
    rw [hcast, hlast]
    cases k with
    | zero =>
      rw [ih (fun i => u i.castSucc) 0]
      have he0 : elemSym (m + 1) (Fin.cons x (fun i => u i.castSucc)) 0 = 1 := rfl
      have he0' : elemSym (m + 1) u 0 = 1 := rfl
      have he1 : elemSym (m + 1) u 1 =
          elemSym m (fun i => u i.castSucc) 1 + u (Fin.last m) * elemSym m (fun i => u i.castSucc) 0 := rfl
      have he0'' : elemSym m (fun i => u i.castSucc) 0 = 1 := by cases m <;> rfl
      rw [he0, he0', he1, he0'']
      ring
    | succ k =>
      rw [ih (fun i => u i.castSucc) (k + 1), ih (fun i => u i.castSucc) k]
      change _ = (elemSym m (fun i => u i.castSucc) (k + 2) +
          u (Fin.last m) * elemSym m (fun i => u i.castSucc) (k + 1)) +
          x * (elemSym m (fun i => u i.castSucc) (k + 1) + u (Fin.last m) * elemSym m (fun i => u i.castSucc) k)
      ring

lemma elemSym_mul_scale (m : ℕ) (u : Fin m → ℂ) (c : ℂ) (d : ℕ) :
    elemSym m (fun i => u i * c) d = elemSym m u d * c ^ d := by
  induction m generalizing d with
  | zero => cases d <;> simp [elemSym]
  | succ m ih =>
    cases d with
    | zero => simp [elemSym]
    | succ d =>
      simp only [elemSym, ih]
      ring

lemma elemSym_div_scale (m : ℕ) (u : Fin m → ℂ) (c : ℂ) (d : ℕ) :
    elemSym m (fun i => u i / c) d = elemSym m u d / c ^ d := by
  induction m generalizing d with
  | zero => cases d <;> simp [elemSym]
  | succ m ih =>
    cases d with
    | zero => simp [elemSym]
    | succ d =>
      simp only [elemSym, ih]
      by_cases hc : c = 0
      · simp [hc, pow_succ]
      · field_simp [hc]
        ring

theorem prod_one_sub_eq_sum_elemSym :
    ∀ (m : ℕ) (w : Fin m → ℂ) (z : ℂ),
      (∏ k : Fin m, (1 - w k * z)) = ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m w d * z ^ d := by
  intro m
  induction m with
  | zero =>
    intro w z
    simp [elemSym]
  | succ m ih =>
    intro w z
    rw [Fin.prod_univ_castSucc, ih (fun i => w i.castSucc) z]
    have hlast : elemSym m (fun i => w i.castSucc) (m + 1) = 0 :=
      elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
    symm
    rw [Finset.sum_range_succ']
    have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
    rw [he0_succ]
    simp only [pow_zero, mul_one]
    have hsplit : ∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym (m + 1) w (d + 1) * z ^ (d + 1) =
        (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) -
        (w (Fin.last m) * z) * (∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [elemSym]
      ring
    rw [hsplit]
    have h1 : (∑ d ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ (d + 1) * elemSym m (fun i => w i.castSucc) (d + 1) * z ^ (d + 1)) + 1 =
        ∑ d ∈ Finset.range (m + 1), (-1 : ℂ) ^ d * elemSym m (fun i => w i.castSucc) d * z ^ d := by
      rw [Finset.sum_range_succ, hlast, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
      simp [he0]
    linear_combination h1

theorem is_critical_point_inv {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (derivative (polyFromInvCrits n w)).eval (w j)⁻¹ = 0 := by
  rw [derivative_polyFromInvCrits, eval_finset_sum_c]
  have h1 : ∑ m ∈ Finset.range n,
      (C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval (w j)⁻¹ =
      ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) w m * ((w j)⁻¹) ^ m := by
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hnn]
    apply Finset.sum_congr rfl
    intro m _; simp
  rw [h1, ← prod_one_sub_eq_sum_elemSym]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [mul_inv_cancel₀ hwj, sub_self]

theorem eval_div_eq_dualSmaleQuotient {n : ℕ} (w : Fin (n - 1) → ℂ)
    (j : Fin (n - 1)) (hwj : w j ≠ 0) :
    (polyFromInvCrits n w).eval (w j)⁻¹ / (w j)⁻¹ = dualSmaleQuotient n w j := by
  unfold polyFromInvCrits dualSmaleQuotient
  rw [eval_finset_sum_c, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv]
  rw [elemSym_mul_scale]
  field_simp [hwj]
  rw [pow_succ']
  have h1 : w j * (1 / w j) = 1 := mul_one_div_cancel hwj
  linear_combination (elemSym (n - 1) w m * (1 / w j) ^ m) * h1

/-- Symmetric multiaffine form `P1Form n w_rest = ∑_{m=0}^{n-2} (-1)^m e_m(w_rest) / ((m + 1)(m + 2))`. -/
noncomputable def P1Form (n : ℕ) (w_rest : Fin (n - 2) → ℂ) : ℂ :=
  symMultiaffine (n - 2) (fun m => (-1 : ℂ) ^ m / (((m + 1) * (m + 2) : ℕ) : ℂ)) w_rest

/-- Diagonal polynomial `G_n(w) = ∑_{m=0}^{n-2} (-1)^m C(n-2, m) w^m / ((m+1)(m+2))`. -/
noncomputable def GnPoly (n : ℕ) (w : ℂ) : ℂ :=
  P1Form n (fun _ => w)

theorem dualSmaleQuotient_at_one (n : ℕ) (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hlast : w ⟨n - 2, by omega⟩ = 1) :
    dualSmaleQuotient n w ⟨n - 2, by omega⟩ =
      P1Form n (fun i => w ⟨i.val, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold dualSmaleQuotient P1Form symMultiaffine
  have hdiv : (fun k : Fin (m + 1) => w k / w (Fin.last m)) = w := by
    ext k
    have hl : w (Fin.last m) = 1 := hlast
    rw [hl, div_one]
  change (∑ k ∈ Finset.range (m + 2), ((-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ)) *
      elemSym (m + 1) (fun k => w k / w (Fin.last m)) k) =
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℂ) ^ k / (((k + 1) * (k + 2) : ℕ) : ℂ)) *
        elemSym m (fun i => w i.castSucc) k
  rw [hdiv]
  have hvlast : w (Fin.last m) = 1 := hlast
  have hgt : elemSym m (fun i => w i.castSucc) (m + 1) = 0 :=
    elemSym_eq_zero_of_lt m _ (m + 1) (by omega)
  rw [Finset.sum_range_succ']
  have he0_succ : elemSym (m + 1) w 0 = 1 := rfl
  rw [he0_succ]
  simp only [pow_zero, Nat.cast_one, div_one, mul_one, zero_add]
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym (m + 1) w (j + 1) =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) +
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [elemSym, hvlast, one_mul]
    ring
  rw [hsplit]
  have hshift : (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) + 1 =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j := by
    rw [Finset.sum_range_succ, hgt, mul_zero, add_zero]
    rw [Finset.sum_range_succ']
    have he0 : elemSym m (fun i => w i.castSucc) 0 = 1 := by cases m <;> rfl
    simp only [he0, pow_zero, zero_add, Nat.cast_one, div_one, mul_one]
  have hsum : (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) (j + 1)) +
      (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) + 1 =
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ j / ((j + 1 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) +
      (∑ j ∈ Finset.range (m + 1), ((-1 : ℂ) ^ (j + 1) / ((j + 2 : ℕ) : ℂ)) * elemSym m (fun i => w i.castSucc) j) := by
    linear_combination hshift
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (((j + 1) * (j + 2) : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) * ((j + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  have hcast2 : ((j + 2 : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  field_simp [h1, h2]
  rw [hcast2]
  ring

/-- **Exact Integer-Coefficient Identity for `252 * 10 * P(1)` at degree `n = 10`**:
    `252 * 10 * P1Form 10 w = 1260 - 420 e_1 + 210 e_2 - 126 e_3 + 84 e_4 - 60 e_5 + 45 e_6 - 35 e_7 + 28 e_8`. -/
theorem exact_p1_deg10_integer_identity (w : Fin 8 → ℂ) :
    (252 : ℂ) * 10 * P1Form 10 w =
      1260 - 420 * elemSym 8 w 1 + 210 * elemSym 8 w 2 - 126 * elemSym 8 w 3 +
      84 * elemSym 8 w 4 - 60 * elemSym 8 w 5 + 45 * elemSym 8 w 6 - 35 * elemSym 8 w 7 +
      28 * elemSym 8 w 8 := by
  unfold P1Form symMultiaffine
  simp only [show 10 - 2 = 8 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  have he0 : elemSym 8 w 0 = 1 := rfl
  rw [he0]
  norm_num
  ring

/-- **Exact Integer-Coefficient Identity for `252 * 10 * G_10(w)`**:
    `252 * 10 * GnPoly 10 w = 1260 - 3360 w + 5880 w^2 - 7056 w^3 + 5880 w^4 - 3360 w^5 + 1260 w^6 - 280 w^7 + 28 w^8`. -/
theorem exact_G10_integer_identity (w : ℂ) :
    (252 : ℂ) * 10 * GnPoly 10 w =
      1260 - 3360 * w + 5880 * w ^ 2 - 7056 * w ^ 3 + 5880 * w ^ 4 -
      3360 * w ^ 5 + 1260 * w ^ 6 - 280 * w ^ 7 + 28 * w ^ 8 := by
  unfold GnPoly
  rw [exact_p1_deg10_integer_identity]
  simp only [elemSym_const]
  norm_num [Nat.choose]
  ring

/-- **Exact Integer-Coefficient Identity for `252 * 10 * H_10^(2)(a, b, v)`** (Stage 1c + Stage 0):
    For `w = Fin.cons a (Fin.cons b (fun _ : Fin 6 => v))`,
    `252 * 10 * P1Form 10 w = A(v) + (a + b) * B(v) + a * b * C(v)` matching `H10_2_A/B/C` in `bounds.rs`. -/
theorem exact_H10_2_integer_identity (a b v : ℂ) :
    (252 : ℂ) * 10 * P1Form 10 (Fin.cons a (Fin.cons b (fun _ : Fin 6 => v))) =
      (1260 - 2520 * v + 3150 * v ^ 2 - 2520 * v ^ 3 + 1260 * v ^ 4 - 360 * v ^ 5 + 45 * v ^ 6) +
      (a + b) * (-420 + 1260 * v - 1890 * v ^ 2 + 1680 * v ^ 3 - 900 * v ^ 4 + 270 * v ^ 5 - 35 * v ^ 6) +
      a * b * (210 - 756 * v + 1260 * v ^ 2 - 1200 * v ^ 3 + 675 * v ^ 4 - 210 * v ^ 5 + 28 * v ^ 6) := by
  rw [exact_p1_deg10_integer_identity]
  set u7 : Fin 7 → ℂ := Fin.cons b (fun _ : Fin 6 => v)
  have he8 : ∀ k, elemSym 8 (Fin.cons a u7) (k + 1) = elemSym 7 u7 (k + 1) + a * elemSym 7 u7 k :=
    fun k => elemSym_cons 7 a u7 k
  have he7 : ∀ k, elemSym 7 u7 (k + 1) = elemSym 6 (fun _ => v) (k + 1) + b * elemSym 6 (fun _ => v) k :=
    fun k => elemSym_cons 6 b (fun _ : Fin 6 => v) k
  have hgt7 : elemSym 7 u7 8 = 0 := elemSym_eq_zero_of_lt 7 u7 8 (by omega)
  have hgt6_7 : elemSym 6 (fun _ => v) 7 = 0 := elemSym_eq_zero_of_lt 6 _ 7 (by omega)
  have he7_0 : elemSym 7 u7 0 = 1 := rfl
  have he6_0 : elemSym 6 (fun _ => v) 0 = 1 := rfl
  rw [he8 0, he8 1, he8 2, he8 3, he8 4, he8 5, he8 6, he8 7, hgt7, he7_0]
  rw [he7 0, he7 1, he7 2, he7 3, he7 4, he7 5, he7 6, hgt6_7, he6_0]
  simp only [elemSym_const]
  norm_num [Nat.choose]
  ring

/-- **Exact Reciprocal-Polynomial Identity for `252 * 10 * P(zeta_j) / zeta_j` at degree `n = 10`**:
    Directly certifies `B_POLY_252` in `verifier/src/bounds.rs::eval_qj_rigorous`. -/
theorem exact_qj_deg10_zpoly_identity (wj : ℂ) (hwj : wj ≠ 0) (w_other : Fin 7 → ℂ) :
    (252 : ℂ) * 10 * P1Form 10 (Fin.cons (1 / wj) (fun i => w_other i / wj)) =
      (1260 - 420 * (1 / wj))
      + elemSym 7 w_other 1 * (-420 * (1 / wj) + 210 * (1 / wj) ^ 2)
      + elemSym 7 w_other 2 * (210 * (1 / wj) ^ 2 - 126 * (1 / wj) ^ 3)
      + elemSym 7 w_other 3 * (-126 * (1 / wj) ^ 3 + 84 * (1 / wj) ^ 4)
      + elemSym 7 w_other 4 * (84 * (1 / wj) ^ 4 - 60 * (1 / wj) ^ 5)
      + elemSym 7 w_other 5 * (-60 * (1 / wj) ^ 5 + 45 * (1 / wj) ^ 6)
      + elemSym 7 w_other 6 * (45 * (1 / wj) ^ 6 - 35 * (1 / wj) ^ 7)
      + elemSym 7 w_other 7 * (-35 * (1 / wj) ^ 7 + 28 * (1 / wj) ^ 8) := by
  have hgt8 : elemSym 7 w_other 8 = 0 := elemSym_eq_zero_of_lt 7 w_other 8 (by omega)
  have he0 : elemSym 7 w_other 0 = 1 := rfl
  rw [exact_p1_deg10_integer_identity]
  rw [elemSym_cons 7 (1 / wj) _ 0, elemSym_cons 7 (1 / wj) _ 1, elemSym_cons 7 (1 / wj) _ 2,
      elemSym_cons 7 (1 / wj) _ 3, elemSym_cons 7 (1 / wj) _ 4, elemSym_cons 7 (1 / wj) _ 5,
      elemSym_cons 7 (1 / wj) _ 6, elemSym_cons 7 (1 / wj) _ 7]
  simp only [elemSym_div_scale, he0, hgt8]
  field_simp [hwj]
  ring

/-- **Exact Diagonal Identity for Max-Modulus `Q_j` GWS (`Stage 1a-Q` `SafeQBoxes`)**:
    When all 7 ratios `u_k = w_k / a` collapse via GWS to a single point `u : ℂ`,
    `252 * 10 * Q_diag(x, u) = P_0(u) + x * P_1(u)` (`x = 1 / a`), directly certifying
    `eval_qdiag_252_lb` in `verifier/src/bounds.rs`. -/
theorem exact_Qdiag_deg10_integer_identity (x u : ℂ) :
    (252 : ℂ) * 10 * P1Form 10 (Fin.cons x (fun _ : Fin 7 => u)) =
      (1260 - 2940 * u + 4410 * u ^ 2 - 4410 * u ^ 3 + 2940 * u ^ 4 - 1260 * u ^ 5 + 315 * u ^ 6 - 35 * u ^ 7) +
      x * (-420 + 1470 * u - 2646 * u ^ 2 + 2940 * u ^ 3 - 2100 * u ^ 4 + 945 * u ^ 5 - 245 * u ^ 6 + 28 * u ^ 7) := by
  have hgt8 : elemSym 7 (fun _ => u) 8 = 0 := elemSym_eq_zero_of_lt 7 _ 8 (by omega)
  have he0 : elemSym 7 (fun _ => u) 0 = 1 := rfl
  rw [exact_p1_deg10_integer_identity]
  rw [elemSym_cons 7 x _ 0, elemSym_cons 7 x _ 1, elemSym_cons 7 x _ 2,
      elemSym_cons 7 x _ 3, elemSym_cons 7 x _ 4, elemSym_cons 7 x _ 5,
      elemSym_cons 7 x _ 6, elemSym_cons 7 x _ 7]
  rw [hgt8, he0]
  simp only [elemSym_const]
  norm_num [Nat.choose]
  ring

end DualSmaleN10
