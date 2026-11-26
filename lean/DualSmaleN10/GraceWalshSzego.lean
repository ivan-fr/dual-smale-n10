/-
  DualSmaleN10/GraceWalshSzego.lean

  Self-contained Lean 4 proof of Laguerre's Polar Derivative Theorem and the
  Grace-Walsh-Szego Coincidence Theorem on:
    1. The closed unit disk `‖z‖ ≤ 1` (`grace_walsh_szego_unitDisk`),
    2. Arbitrary origin-centered closed disks `‖z‖ ≤ r` (`grace_walsh_szego_disk`),
    3. Arbitrary off-center closed disks `‖z - c0‖ ≤ r` (`grace_walsh_szego_closedDisk`),
       directly backing Stage 1a (`SafeDisks`) and Stage 1a-Q (`SafeQBoxes`).
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Complex

namespace DualSmaleN10

/-- Key algebraic identity for Laguerre's polar derivative theorem on the closed unit disk. -/
lemma mobius_re_pos_of_norm_gt {a w z : ℂ} (ha : 1 < ‖a‖) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hwz : w ≠ z) :
    0 < ((1 - z * starRingEnd ℂ w) * ((a - w) / (a - z))).re := by
  have haz : a - z ≠ 0 := by
    intro h
    have h1 : a = z := sub_eq_zero.mp h
    rw [h1] at ha
    linarith
  set t : ℂ := (a - w) / (a - z)
  have ht1 : t - 1 = (z - w) / (a - z) := by
    dsimp [t]
    field_simp [haz]
    ring
  have htz : t * z - w = a * ((z - w) / (a - z)) := by
    dsimp [t]
    field_simp [haz]
    ring
  have h_ns : Complex.normSq (t * z - w) - Complex.normSq (t - 1) =
      (Complex.normSq a - 1) * Complex.normSq ((z - w) / (a - z)) := by
    rw [htz, ht1, map_mul]
    ring
  have h_exp : Complex.normSq (t * z - w) - Complex.normSq (t - 1) =
      2 * ((1 - z * starRingEnd ℂ w) * t).re -
      (1 - Complex.normSq z) * Complex.normSq t - (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  have ha2 : 1 < Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hw2 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hz2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
  have hfrac_pos : 0 < Complex.normSq ((z - w) / (a - z)) :=
    Complex.normSq_pos.mpr (div_ne_zero hzw haz)
  have ht_nonneg : 0 ≤ Complex.normSq t := Complex.normSq_nonneg t
  nlinarith

/-- For `‖z‖ ≤ 1`, `‖w‖ ≤ 1`, `w ≠ z`, we have `0 < (1 - z * conj w).re`. -/
lemma one_sub_mul_conj_re_pos {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hwz : w ≠ z) :
    0 < (1 - z * starRingEnd ℂ w).re := by
  have h_id : 2 * (1 - z * starRingEnd ℂ w).re =
      (1 - Complex.normSq z) + (1 - Complex.normSq w) + Complex.normSq (z - w) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.one_re, Complex.conj_re, Complex.conj_im]
    ring
  have hw2 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hz2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hzw : 0 < Complex.normSq (z - w) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hwz))
  linarith

/-- Polar derivative of a polynomial `P` of formal degree `m` with respect to pole `w`. -/
noncomputable def polarDeriv (m : ℕ) (w : ℂ) (P : ℂ[X]) : ℂ[X] :=
  C (m : ℂ) * P + (C w - X) * derivative P

/-- Evaluation of `polarDeriv m w P` on a factored polynomial `C c * ∏ (X - C a_i)` at `z`. -/
lemma eval_polarDeriv_factored (m : ℕ) (w z c : ℂ) (roots : Multiset ℂ)
    (hz_ne : ∀ a ∈ roots, z - a ≠ 0) :
    (polarDeriv m w (C c * (roots.map (fun a => X - C a)).prod)).eval z =
      c * (roots.map (fun a => z - a)).prod *
        (((m : ℂ) - (roots.card : ℂ)) + (roots.map (fun a => (a - w) / (a - z))).sum) := by
  classical
  induction roots using Multiset.induction_on with
  | empty =>
    simp [polarDeriv]; ring
  | cons a s ih =>
    have ha_ne : z - a ≠ 0 := hz_ne a (Multiset.mem_cons_self a s)
    have hs_ne : ∀ b ∈ s, z - b ≠ 0 := fun b hb => hz_ne b (Multiset.mem_cons_of_mem hb)
    have h_ih := ih hs_ne
    set Q : ℂ[X] := C c * (s.map (fun b => X - C b)).prod
    have hPQ : C c * ((a ::ₘ s).map (fun b => X - C b)).prod = (X - C a) * Q := by
      simp [Q, Multiset.map_cons, Multiset.prod_cons]
      ring
    have h_pd : polarDeriv m w ((X - C a) * Q) =
        (X - C a) * polarDeriv m w Q + (C w - X) * Q := by
      unfold polarDeriv
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      ring
    rw [hPQ, h_pd, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_sub,
      eval_C, eval_X, h_ih]
    have hQeval : Q.eval z = c * (s.map (fun b => z - b)).prod := by
      simp [Q, eval_mul, eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [hQeval, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Multiset.map_cons, Multiset.sum_cons]
    have haz : a - z ≠ 0 := fun h => ha_ne (by linear_combination -h)
    push_cast
    field_simp [haz]
    ring

/-- **Laguerre's Polar Derivative Theorem on the Closed Unit Disk**. -/
theorem laguerre_polar_outside_closedUnitDisk {m : ℕ} (hm : 1 ≤ m) {P : ℂ[X]}
    (hdeg : P.natDegree ≤ m) (hno : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → (polarDeriv m w P).eval z ≠ 0 := by
  intro z hz hzero
  have hP0 : P ≠ 0 := by
    intro h; exact hno 0 (by simp) (by simp [h])
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hfac : C P.leadingCoeff * (P.roots.map fun a => X - C a).prod = P :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hroots_gt : ∀ a ∈ P.roots, 1 < ‖a‖ := by
    intro a ha
    by_contra hle
    push Not at hle
    have h0 : P.eval a = 0 := (Polynomial.mem_roots hP0).mp ha
    exact hno a hle h0
  have hz_ne : ∀ a ∈ P.roots, z - a ≠ 0 := by
    intro a ha hza
    have h1 : a = z := (sub_eq_zero.mp hza).symm
    have hgt := hroots_gt a ha
    rw [h1] at hgt
    linarith
  have h_eval := eval_polarDeriv_factored m w z P.leadingCoeff P.roots hz_ne
  rw [hfac] at h_eval
  rw [h_eval] at hzero
  have hprod_ne : (P.roots.map (fun a => z - a)).prod ≠ 0 := by
    intro hp
    rw [Multiset.prod_eq_zero_iff] at hp
    rcases Multiset.mem_map.mp hp with ⟨a, ha, hza⟩
    exact hz_ne a ha hza
  have hsum_zero : ((m : ℂ) - (P.roots.card : ℂ)) +
      (P.roots.map (fun a => (a - w) / (a - z))).sum = 0 := by
    have hmul_ne : P.leadingCoeff * (P.roots.map (fun a => z - a)).prod ≠ 0 :=
      mul_ne_zero hlc hprod_ne
    exact (mul_eq_zero.mp hzero).resolve_left hmul_ne
  by_cases hwz : w = z
  · subst hwz
    have hmap : P.roots.map (fun a => (a - w) / (a - w)) = Multiset.replicate P.roots.card (1 : ℂ) := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp, fun x hx => ?_⟩
      rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
      have haz : a - w ≠ 0 := fun h => hz_ne a ha (by linear_combination -h)
      exact div_self haz
    rw [hmap, Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hsum_zero
    have hm_zero : (m : ℂ) = 0 := by linear_combination hsum_zero
    have hm0 : m = 0 := Nat.cast_eq_zero.mp hm_zero
    omega
  · set u : ℂ := 1 - z * starRingEnd ℂ w
    have hu_re_pos : 0 < u.re := one_sub_mul_conj_re_pos hw hz hwz
    have hmul0 : (u * (((m : ℂ) - (P.roots.card : ℂ)) +
        (P.roots.map (fun a => (a - w) / (a - z))).sum)).re = 0 := by
      rw [hsum_zero, mul_zero, Complex.zero_re]
    have h_term1 : 0 ≤ (u * ((m : ℂ) - (P.roots.card : ℂ))).re := by
      have hcard_le : P.roots.card ≤ m := hcard ▸ hdeg
      have hsub : ((m : ℂ) - (P.roots.card : ℂ)) = ((m - P.roots.card : ℕ) : ℂ) := by
        rw [Nat.cast_sub hcard_le]
      rw [hsub]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      exact mul_nonneg (le_of_lt hu_re_pos) (Nat.cast_nonneg _)
    have h_sum_re : ∀ s : Multiset ℂ, (∀ a ∈ s, 1 < ‖a‖) →
        0 ≤ (u * (s.map (fun a => (a - w) / (a - z))).sum).re ∧
        (s ≠ 0 → 0 < (u * (s.map (fun a => (a - w) / (a - z))).sum).re) := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨by simp, fun h => (h rfl).elim⟩
      | cons a s ih =>
        intro hall
        have ha : 1 < ‖a‖ := hall a (Multiset.mem_cons_self a s)
        have hs : ∀ b ∈ s, 1 < ‖b‖ := fun b hb => hall b (Multiset.mem_cons_of_mem hb)
        have hpos_a : 0 < (u * ((a - w) / (a - z))).re := mobius_re_pos_of_norm_gt ha hw hz hwz
        have hge_s := (ih hs).1
        rw [Multiset.map_cons, Multiset.sum_cons, mul_add, Complex.add_re]
        exact ⟨by linarith, fun _ => by linarith⟩
    have h_re := h_sum_re P.roots hroots_gt
    rw [mul_add, Complex.add_re] at hmul0
    by_cases hne : P.roots = 0
    · have hcard0 : P.roots.card = 0 := by rw [hne]; rfl
      have hpos1 : 0 < (u * ((m : ℂ) - (P.roots.card : ℂ))).re := by
        rw [hcard0, Nat.cast_zero, sub_zero]
        simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        exact mul_pos hu_re_pos hm_pos
      linarith [h_re.1]
    · linarith [h_re.2 hne]

/-- Elementary symmetric polynomial `e_k(z_0, ..., z_{m-1})` of degree `k` in `m` variables. -/
noncomputable def elemSym : (m : ℕ) → (Fin m → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | m + 1, z, k + 1 =>
      elemSym m (fun i => z i.castSucc) (k + 1) +
      z (Fin.last m) * elemSym m (fun i => z i.castSucc) k

lemma elemSym_const (m : ℕ) (ζ : ℂ) : ∀ k, elemSym m (fun _ => ζ) k = (Nat.choose m k : ℂ) * ζ ^ k := by
  induction m with
  | zero =>
    intro k
    cases k <;> simp [elemSym]
  | succ m ih =>
    intro k
    cases k with
    | zero => simp [elemSym]
    | succ k =>
      simp only [elemSym, ih, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Symmetric multiaffine form `F_m(c; z) = ∑_{k=0}^m c_k * e_k(z)`. -/
noncomputable def symMultiaffine (m : ℕ) (c : ℕ → ℂ) (z : Fin m → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), c k * elemSym m z k

/-- Diagonal polynomial `P_m(c)(X) = ∑_{k=0}^m C(m, k) * c_k * X^k`. -/
noncomputable def diagPoly (m : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ((Nat.choose m k : ℂ) * c k) * X ^ k

lemma eval_diagPoly (m : ℕ) (c : ℕ → ℂ) (ζ : ℂ) :
    (diagPoly m c).eval ζ = symMultiaffine m c (fun _ => ζ) := by
  unfold diagPoly symMultiaffine
  change (Polynomial.evalRingHom ζ) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (C ((Nat.choose m k : ℂ) * c k) * X ^ k).eval ζ = _
  rw [eval_mul, eval_C, eval_pow, eval_X, elemSym_const]
  ring

lemma natDegree_diagPoly_le (m : ℕ) (c : ℕ → ℂ) : (diagPoly m c).natDegree ≤ m := by
  unfold diagPoly
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun k hk => ?_⟩
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hkm

/-- Splitting off the last variable `z (Fin.last m)` from `symMultiaffine (m + 1)`. -/
lemma symMultiaffine_succ (m : ℕ) (c : ℕ → ℂ) (z : Fin (m + 1) → ℂ) :
    symMultiaffine (m + 1) c z =
      symMultiaffine m (fun k => c k + z (Fin.last m) * c (k + 1)) (fun i => z i.castSucc) := by
  unfold symMultiaffine
  have h_zero : elemSym m (fun i => z i.castSucc) (m + 1) = 0 := by
    clear c
    have hgt : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ), n < k → elemSym n v k = 0 := by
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
    exact hgt m _ (m + 1) (by omega)
  rw [Finset.sum_range_succ']
  simp only [elemSym, mul_one]
  have hsplit : ∑ k ∈ Finset.range (m + 1),
      c (k + 1) * (elemSym m (fun i => z i.castSucc) (k + 1) +
        z (Fin.last m) * elemSym m (fun i => z i.castSucc) k) =
      (∑ k ∈ Finset.range (m + 1), c (k + 1) * elemSym m (fun i => z i.castSucc) (k + 1)) +
      (∑ k ∈ Finset.range (m + 1), z (Fin.last m) * c (k + 1) * elemSym m (fun i => z i.castSucc) k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hsplit]
  have hshift : (∑ k ∈ Finset.range (m + 1), c (k + 1) * elemSym m (fun i => z i.castSucc) (k + 1)) + c 0 =
      ∑ k ∈ Finset.range (m + 1), c k * elemSym m (fun i => z i.castSucc) k := by
    rw [Finset.sum_range_succ, h_zero, mul_zero, add_zero]
    rw [Finset.sum_range_succ']
    have he0 : elemSym m (fun i => z i.castSucc) 0 = 1 := by cases m <;> rfl
    rw [he0, mul_one]
  calc
    (∑ k ∈ Finset.range (m + 1), c (k + 1) * elemSym m (fun i => z i.castSucc) (k + 1)) +
        (∑ k ∈ Finset.range (m + 1), z (Fin.last m) * c (k + 1) * elemSym m (fun i => z i.castSucc) k) + c 0
      = ((∑ k ∈ Finset.range (m + 1), c (k + 1) * elemSym m (fun i => z i.castSucc) (k + 1)) + c 0) +
        (∑ k ∈ Finset.range (m + 1), z (Fin.last m) * c (k + 1) * elemSym m (fun i => z i.castSucc) k) := by ring
    _ = (∑ k ∈ Finset.range (m + 1), c k * elemSym m (fun i => z i.castSucc) k) +
        (∑ k ∈ Finset.range (m + 1), z (Fin.last m) * c (k + 1) * elemSym m (fun i => z i.castSucc) k) := by rw [hshift]
    _ = ∑ k ∈ Finset.range (m + 1), (c k + z (Fin.last m) * c (k + 1)) * elemSym m (fun i => z i.castSucc) k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _; ring

/-- Exact identity connecting `polarDeriv (m + 1) w (diagPoly (m + 1) c)` to `diagPoly m`. -/
lemma polarDeriv_diagPoly_succ (m : ℕ) (w : ℂ) (c : ℕ → ℂ) :
    polarDeriv (m + 1) w (diagPoly (m + 1) c) =
      C ((m + 1 : ℕ) : ℂ) * diagPoly m (fun k => c k + w * c (k + 1)) := by
  apply Polynomial.funext
  intro ζ
  have h_deriv : (derivative (diagPoly (m + 1) c)).eval ζ =
      ∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k := by
    unfold diagPoly
    rw [map_sum]
    change (Polynomial.evalRingHom ζ) _ = _
    rw [map_sum, Finset.sum_range_succ']
    simp only [Polynomial.coe_evalRingHom, pow_zero, mul_one, derivative_C, eval_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
    ring
  simp only [polarDeriv, eval_add, eval_mul, eval_C, eval_sub, eval_X, h_deriv]
  rw [eval_diagPoly, eval_diagPoly]
  unfold symMultiaffine
  simp only [elemSym_const]
  have h1 : ((m + 1 : ℕ) : ℂ) * (∑ k ∈ Finset.range (m + 2), c k * ((Nat.choose (m + 1) k : ℂ) * ζ ^ k)) -
      ζ * (∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k) =
      ∑ k ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * c k * ζ ^ k) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, mul_add]
    rw [Finset.mul_sum]
    have hshift : ζ * (∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k) =
        (∑ k ∈ Finset.range (m + 1), ((k : ℂ) * (Nat.choose (m + 1) k : ℂ) * c k) * ζ ^ k) +
        (((m + 1 : ℕ) : ℂ) * c (m + 1) * ζ ^ (m + 1)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k, ζ * (((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k) =
          (((k + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1)) * ζ ^ (k + 1) := by
        intro k; ring
      simp_rw [hterm]
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
      have h0 : ∑ k ∈ Finset.range (m + 1), ((k : ℂ) * (Nat.choose (m + 1) k : ℂ) * c k) * ζ ^ k =
          ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℂ) * (Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1)) * ζ ^ (k + 1) := by
        rw [Finset.sum_range_succ']; simp
      rw [h0]
    rw [hshift]
    have hsub : (∑ k ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℂ) * (c k * ((Nat.choose (m + 1) k : ℂ) * ζ ^ k))) +
        ((m + 1 : ℕ) : ℂ) * (c (m + 1) * ζ ^ (m + 1)) -
        ((∑ k ∈ Finset.range (m + 1), ((k : ℂ) * (Nat.choose (m + 1) k : ℂ) * c k) * ζ ^ k) +
          ((m + 1 : ℕ) : ℂ) * c (m + 1) * ζ ^ (m + 1)) =
        ∑ k ∈ Finset.range (m + 1),
          (((m + 1 : ℕ) : ℂ) - (k : ℂ)) * (Nat.choose (m + 1) k : ℂ) * c k * ζ ^ k := by
      have hcancel : ∀ A B C : ℂ, A + C - (B + C) = A - B := fun _ _ _ => by ring
      have hC : ((m + 1 : ℕ) : ℂ) * (c (m + 1) * ζ ^ (m + 1)) = ((m + 1 : ℕ) : ℂ) * c (m + 1) * ζ ^ (m + 1) := by ring
      rw [hC, hcancel, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsub]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcomb : (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
      have hsym1 : Nat.choose (m + 1) k = Nat.choose (m + 1) (m + 1 - k) :=
        (Nat.choose_symm (by omega)).symm
      have hsym2 : Nat.choose m k = Nat.choose m (m - k) := (Nat.choose_symm hkm).symm
      rw [hsym1, hsym2]
      have hsucc : m + 1 - k = (m - k) + 1 := by omega
      rw [hsucc]
      have hrec := Nat.add_one_mul_choose_eq m (m - k)
      linarith
    have hcombC : (((m + 1 : ℕ) : ℂ) - (k : ℂ)) * (Nat.choose (m + 1) k : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) := by
      have hsub_nat : (((m + 1 : ℕ) : ℂ) - (k : ℂ)) = ((m + 1 - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub_nat]
      exact_mod_cast hcomb
    calc
      (((m + 1 : ℕ) : ℂ) - (k : ℂ)) * (Nat.choose (m + 1) k : ℂ) * c k * ζ ^ k
        = (((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ)) * c k * ζ ^ k := by rw [hcombC]
      _ = ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * c k * ζ ^ k) := by ring
  have h2 : w * (∑ k ∈ Finset.range (m + 1),
        ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k) =
      ∑ k ∈ Finset.range (m + 1),
        ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * (w * c (k + 1)) * ζ ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hcomb : Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k := by
      have := Nat.add_one_mul_choose_eq m k
      linarith
    have hcombC : (Nat.choose (m + 1) (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ) := by exact_mod_cast hcomb
    calc
      w * (((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k)
        = w * c (k + 1) * ((Nat.choose (m + 1) (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k := by ring
      _ = w * c (k + 1) * (((m + 1 : ℕ) : ℂ) * (Nat.choose m k : ℂ)) * ζ ^ k := by rw [hcombC]
      _ = ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * (w * c (k + 1)) * ζ ^ k) := by ring
  calc
    ((m + 1 : ℕ) : ℂ) * (∑ k ∈ Finset.range (m + 2), c k * ((Nat.choose (m + 1) k : ℂ) * ζ ^ k)) +
        (w - ζ) * (∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k)
      = (((m + 1 : ℕ) : ℂ) * (∑ k ∈ Finset.range (m + 2), c k * ((Nat.choose (m + 1) k : ℂ) * ζ ^ k)) -
          ζ * (∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k)) +
        w * (∑ k ∈ Finset.range (m + 1), ((Nat.choose (m + 1) (k + 1) : ℂ) * c (k + 1) * ((k + 1 : ℕ) : ℂ)) * ζ ^ k) := by ring
    _ = (∑ k ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * c k * ζ ^ k)) +
        (∑ k ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℂ) * ((Nat.choose m k : ℂ) * (w * c (k + 1)) * ζ ^ k)) := by rw [h1, h2]
    _ = ((m + 1 : ℕ) : ℂ) * ∑ k ∈ Finset.range (m + 1), (c k + w * c (k + 1)) * ((Nat.choose m k : ℂ) * ζ ^ k) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _; ring

/-- **Grace-Walsh-Szego Coincidence Theorem on the Closed Unit Disk**. -/
theorem grace_walsh_szego_unitDisk :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (c : ℕ → ℂ) (z : Fin m → ℂ),
      (∀ i, ‖z i‖ ≤ 1) →
      ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ symMultiaffine m c z = symMultiaffine m c (fun _ => ζ) := by
  intro m hm
  have h_zero : ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ → ℂ) (z : Fin n → ℂ),
      (∀ i, ‖z i‖ ≤ 1) →
      (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (diagPoly n c).eval ζ ≠ 0) →
      symMultiaffine n c z ≠ 0 := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
      intro _ c z hz hno
      cases n with
      | zero =>
        have h_eq : symMultiaffine 1 c z = (diagPoly 1 c).eval (z 0) := by
          rw [eval_diagPoly]
          congr 1
          ext i
          fin_cases i; rfl
        rw [h_eq]
        exact hno (z 0) (hz 0)
      | succ k =>
        rw [symMultiaffine_succ]
        set w := z (Fin.last (k + 1))
        have hw : ‖w‖ ≤ 1 := hz (Fin.last (k + 1))
        set c' : ℕ → ℂ := fun j => c j + w * c (j + 1)
        apply ih (by omega) c' (fun i => z i.castSucc) (fun i => hz i.castSucc)
        intro ζ hζ h0
        have hpd := laguerre_polar_outside_closedUnitDisk (m := k + 2) (by omega)
          (natDegree_diagPoly_le (k + 2) c) hno hw ζ hζ
        rw [polarDeriv_diagPoly_succ (k + 1) w c, eval_mul, eval_C] at hpd
        exact hpd (by rw [h0, mul_zero])
  intro c z hz
  by_contra h_none
  push Not at h_none
  set val := symMultiaffine m c z
  set c' : ℕ → ℂ := fun k => if k = 0 then c 0 - val else c k
  have hshift_eq : ∀ v : Fin m → ℂ, symMultiaffine m c' v = symMultiaffine m c v - val := by
    intro v
    unfold symMultiaffine
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have he0 : elemSym m v 0 = 1 := by cases m <;> rfl
    have hrest : ∑ k ∈ Finset.range m, c' (k + 1) * elemSym m v (k + 1) =
        ∑ k ∈ Finset.range m, c (k + 1) * elemSym m v (k + 1) := by
      apply Finset.sum_congr rfl
      intro k _; simp [c']
    rw [hrest, he0]
    simp [c']
    ring
  have hno : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (diagPoly m c').eval ζ ≠ 0 := by
    intro ζ hζ h0
    rw [eval_diagPoly, hshift_eq] at h0
    exact h_none ζ hζ (sub_eq_zero.mp h0).symm
  have hne := h_zero m hm c' z hz hno
  rw [hshift_eq] at hne
  exact hne (sub_self val)

/-- Scaled closed disk version of Grace-Walsh-Szego around the origin: `‖z_i‖ ≤ r`. -/
theorem grace_walsh_szego_disk {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (c : ℕ → ℂ) (z : Fin m → ℂ) (hz : ∀ i, ‖z i‖ ≤ r) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ r ∧ symMultiaffine m c z = symMultiaffine m c (fun _ => ζ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  set u : Fin m → ℂ := fun i => z i / (r : ℂ)
  have hu : ∀ i, ‖u i‖ ≤ 1 := by
    intro i
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    exact (div_le_one hr).mpr (hz i)
  have he_scale : ∀ (n : ℕ) (v : Fin n → ℂ) (k : ℕ),
      elemSym n (fun i => (r : ℂ) * v i) k = (r : ℂ) ^ k * elemSym n v k := by
    intro n
    induction n with
    | zero => intro v k; cases k <;> simp [elemSym]
    | succ n ih =>
      intro v k
      cases k with
      | zero => simp [elemSym]
      | succ k =>
        simp only [elemSym, ih]
        ring
  set c_r : ℕ → ℂ := fun k => c k * (r : ℂ) ^ k
  have hform : ∀ v : Fin m → ℂ, symMultiaffine m c (fun i => (r : ℂ) * v i) = symMultiaffine m c_r v := by
    intro v
    unfold symMultiaffine
    apply Finset.sum_congr rfl
    intro k _
    rw [he_scale]
    dsimp [c_r]; ring
  rcases grace_walsh_szego_unitDisk m hm c_r u hu with ⟨ξ, hξ, heq⟩
  refine ⟨(r : ℂ) * ξ, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    nlinarith
  · have hz_eq : z = fun i => (r : ℂ) * u i := by
      ext i; dsimp [u]; exact (mul_div_cancel₀ _ hrC).symm
    rw [hz_eq, hform, heq, ← hform]

/-- Shifted coefficient sequence for translating a symmetric multiaffine form by `c0 : ℂ`. -/
noncomputable def shiftCoeff (m : ℕ) (c : ℕ → ℂ) (c0 : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m - k + 1), (Nat.choose (m - k) j : ℂ) * c0 ^ j * c (k + j)

lemma symMultiaffine_translate :
    ∀ (m : ℕ) (c : ℕ → ℂ) (c0 : ℂ) (u : Fin m → ℂ),
      symMultiaffine m c (fun i => c0 + u i) = symMultiaffine m (shiftCoeff m c c0) u := by
  intro m
  induction m with
  | zero =>
    intro c c0 u
    simp [symMultiaffine, shiftCoeff, elemSym]
  | succ m ih =>
    intro c c0 u
    rw [symMultiaffine_succ, symMultiaffine_succ]
    have hsplit : symMultiaffine m (fun k => c k + (c0 + u (Fin.last m)) * c (k + 1))
        (fun i => c0 + u i.castSucc) =
        symMultiaffine m (fun k => c k + c0 * c (k + 1)) (fun i => c0 + u i.castSucc) +
        u (Fin.last m) * symMultiaffine m (fun k => c (k + 1)) (fun i => c0 + u i.castSucc) := by
      unfold symMultiaffine
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsplit, ih, ih]
    unfold symMultiaffine
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hshift1 : shiftCoeff m (fun r => c r + c0 * c (r + 1)) c0 k = shiftCoeff (m + 1) c c0 k := by
      unfold shiftCoeff
      set d : ℕ := m - k
      have hd1 : m + 1 - k = d + 1 := by omega
      rw [hd1]
      have h_add : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) * c0 ^ j * (c (k + j) + c0 * c (k + j + 1)) =
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) * c0 ^ j * c (k + j)) +
          (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℂ) * c0 ^ (j + 1) * c (k + (j + 1))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [show k + j + 1 = k + (j + 1) by omega]
        ring
      rw [h_add]
      rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (d + 1) j : ℂ) * c0 ^ j * c (k + j))]
      rw [Finset.sum_range_succ' (f := fun j => (Nat.choose d j : ℂ) * c0 ^ j * c (k + j))]
      rw [Finset.sum_range_succ (f := fun j => (Nat.choose d j : ℂ) * c0 ^ (j + 1) * c (k + (j + 1)))]
      rw [Finset.sum_range_succ (f := fun j => (Nat.choose (d + 1) (j + 1) : ℂ) * c0 ^ (j + 1) * c (k + (j + 1)))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, add_zero]
      have hmid : (∑ j ∈ Finset.range d, (Nat.choose d (j + 1) : ℂ) * c0 ^ (j + 1) * c (k + (j + 1))) +
          (∑ j ∈ Finset.range d, (Nat.choose d j : ℂ) * c0 ^ (j + 1) * c (k + (j + 1))) =
          ∑ j ∈ Finset.range d, (Nat.choose (d + 1) (j + 1) : ℂ) * c0 ^ (j + 1) * c (k + (j + 1)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      linear_combination hmid
    have hshift2 : shiftCoeff m (fun r => c (r + 1)) c0 k = shiftCoeff (m + 1) c c0 (k + 1) := by
      unfold shiftCoeff
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only
      rw [show k + j + 1 = k + 1 + j by omega]
    rw [hshift1, hshift2]
    ring

/-- **Arbitrary Closed-Disk Grace-Walsh-Szego Coincidence Theorem**:
    For ANY center `c0 : ℂ`, radius `r > 0`, and points `z : Fin m → ℂ` with `‖z i - c0‖ ≤ r`,
    there exists a single point `ζ` with `‖ζ - c0‖ ≤ r` such that
      `symMultiaffine m c z = symMultiaffine m c (fun _ => ζ)`.
    Directly backs both Stage 1a (`SafeDisks`) and Stage 1a-Q (`SafeQBoxes`). -/
theorem grace_walsh_szego_closedDisk {m : ℕ} (hm : 1 ≤ m) (c0 : ℂ) {r : ℝ} (hr : 0 < r)
    (c : ℕ → ℂ) (z : Fin m → ℂ) (hz : ∀ i, ‖z i - c0‖ ≤ r) :
    ∃ ζ : ℂ, ‖ζ - c0‖ ≤ r ∧ symMultiaffine m c z = symMultiaffine m c (fun _ => ζ) := by
  set u : Fin m → ℂ := fun i => z i - c0
  have hu : ∀ i, ‖u i‖ ≤ r := hz
  rcases grace_walsh_szego_disk hm hr (shiftCoeff m c c0) u hu with ⟨ξ, hξ, heq⟩
  refine ⟨c0 + ξ, by simpa using hξ, ?_⟩
  have hz_eq : z = fun i => c0 + u i := by ext i; dsimp [u]; ring
  rw [hz_eq, symMultiaffine_translate, heq, ← symMultiaffine_translate]

end DualSmaleN10
