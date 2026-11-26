/-
  DualSmaleN10/IntervalSoundness.lean

  Formal soundness theorems for EVERY mathematical bounding rule used by the outward-rounded
  Rust certifier (`verifier/src/bounds.rs` and `verifier/src/main.rs`) for degree n = 10:
    1. Directional projection bound (`re_dir_mul_le_norm`).
    2. Pairwise and arbitrary weighted simplex convex combination bounds (`convex_combo_re_le_max`,
       `weighted_combo_re_le_max`).
    3. Exact reciprocal polar box containment (`polar_reciprocal_norm_bounds`) and exact reciprocal
       linearization identity & lower bound (`reciprocal_linearization_identity`,
       `reciprocal_linearization_lower_bound`).
    4. Symmetric multiset binary partition completeness (`sym_multiset_binary_split_cover`).
    5. Generalized McCormick degree-2 bilinear envelope (`mccormick_bilinear_lb`),
       directly certifying the 112-term degree-2 tightening in `eval_p1_rigorous`.
    6. Exact polar-sector-in-disk containment by convexity in `r` (`polar_sector_in_disk_sound`),
       directly certifying `SafeDisks::pbox_in_disk`.
    7. Max-modulus `Q_j` Grace-Walsh-Szego collapse (`safe_qbox_max_modulus_gws_sound`),
       directly certifying Stage 1a-Q `SafeQBoxes` (`certify_safe_qbox`).
-/

import DualSmaleN10.PolynomialReduction

open scoped BigOperators
open Complex

namespace DualSmaleN10

/-- **Rule 1 (Directional Projection Soundness)**:
    For any direction `d : ℂ` with `‖d‖ ≤ 1` and any `z : ℂ`, `(d * z).re ≤ ‖z‖`. -/
theorem re_dir_mul_le_norm {d z : ℂ} (hd : ‖d‖ ≤ 1) : (d * z).re ≤ ‖z‖ := by
  calc
    (d * z).re ≤ |((d * z).re)| := le_abs_self _
    _ ≤ ‖d * z‖ := Complex.abs_re_le_norm (d * z)
    _ = ‖d‖ * ‖z‖ := norm_mul d z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg z)
    _ = ‖z‖ := one_mul _

/-- **Rule 2 (Pairwise Convex Combination Pruning Soundness)**. -/
theorem convex_combo_re_le_max {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {d1 d2 z1 z2 : ℂ} (hd1 : ‖d1‖ ≤ 1) (hd2 : ‖d2‖ ≤ 1) :
    (1 - a) * (d1 * z1).re + a * (d2 * z2).re ≤ max ‖z1‖ ‖z2‖ := by
  have h1 : (d1 * z1).re ≤ max ‖z1‖ ‖z2‖ := le_trans (re_dir_mul_le_norm hd1) (le_max_left _ _)
  have h2 : (d2 * z2).re ≤ max ‖z1‖ ‖z2‖ := le_trans (re_dir_mul_le_norm hd2) (le_max_right _ _)
  have hb0 : 0 ≤ 1 - a := by linarith
  calc
    (1 - a) * (d1 * z1).re + a * (d2 * z2).re
      ≤ (1 - a) * max ‖z1‖ ‖z2‖ + a * max ‖z1‖ ‖z2‖ := by
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hb0) (mul_le_mul_of_nonneg_left h2 ha0)
    _ = max ‖z1‖ ‖z2‖ := by ring

/-- **Rule 3 (Weighted Simplex Combination Pruning Soundness)** (dyadic weights `k_i / 256`). -/
theorem weighted_combo_re_le_max {ι : Type*} (S : Finset ι)
    (wt : ι → ℝ) (hwt_nn : ∀ i ∈ S, 0 ≤ wt i) (hwt_sum : ∑ i ∈ S, wt i = 1)
    (d z : ι → ℂ) (hd : ∀ i ∈ S, ‖d i‖ ≤ 1) {M : ℝ} (hM : ∀ i ∈ S, ‖z i‖ ≤ M) :
    ∑ i ∈ S, wt i * (d i * z i).re ≤ M := by
  calc
    ∑ i ∈ S, wt i * (d i * z i).re ≤ ∑ i ∈ S, wt i * M := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_trans (re_dir_mul_le_norm (hd i hi)) (hM i hi)) (hwt_nn i hi)
    _ = (∑ i ∈ S, wt i) * M := (Finset.sum_mul S wt M).symm
    _ = M := by rw [hwt_sum, one_mul]

/-- **Rule 4a (Exact Reciprocal Polar Box Soundness)**: `PBox::inv`. -/
theorem polar_reciprocal_norm_bounds {r0 r1 : ℝ} (hr0 : 0 < r0) {w : ℂ}
    (hlo : r0 ≤ ‖w‖) (hhi : ‖w‖ ≤ r1) :
    1 / r1 ≤ ‖w⁻¹‖ ∧ ‖w⁻¹‖ ≤ 1 / r0 := by
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr0 hlo
  rw [norm_inv, one_div, one_div]
  exact ⟨inv_anti₀ hw_pos hhi, inv_anti₀ hr0 hlo⟩

/-- **Rule 4b (Exact Reciprocal Linearization Identity & Soundness)**: `eval_qj_rigorous`. -/
theorem reciprocal_linearization_identity {w c zc : ℂ} (hw : w ≠ 0) (hc : c ≠ 0) :
    1 / w - zc = (1 / c - zc) - (w - c) / c ^ 2 + (w - c) ^ 2 / (c ^ 2 * w) := by
  field_simp [hw, hc]
  ring

theorem reciprocal_linearization_lower_bound {w c zc g dir : ℂ}
    (hw : w ≠ 0) (hc : c ≠ 0) (hdir : ‖dir‖ ≤ 1) :
    (dir * (g * (-(w - c) / c ^ 2))).re - ‖g‖ * (‖1 / c - zc‖ + ‖w - c‖ ^ 2 / (‖c‖ ^ 2 * ‖w‖))
      ≤ (dir * (g * (1 / w - zc))).re := by
  have hid : dir * (g * (1 / w - zc)) =
      dir * (g * (-(w - c) / c ^ 2)) + dir * (g * ((1 / c - zc) + (w - c) ^ 2 / (c ^ 2 * w))) := by
    rw [reciprocal_linearization_identity hw hc]
    ring
  rw [hid, Complex.add_re]
  set E : ℂ := g * ((1 / c - zc) + (w - c) ^ 2 / (c ^ 2 * w))
  have hE_re : -‖E‖ ≤ (dir * E).re := by
    have habs : |(dir * E).re| ≤ ‖E‖ := by
      calc |(dir * E).re| ≤ ‖dir * E‖ := Complex.abs_re_le_norm _
        _ = ‖dir‖ * ‖E‖ := norm_mul _ _
        _ ≤ 1 * ‖E‖ := mul_le_mul_of_nonneg_right hdir (norm_nonneg _)
        _ = ‖E‖ := one_mul _
    exact (abs_le.mp habs).1
  have hE_norm : ‖E‖ ≤ ‖g‖ * (‖1 / c - zc‖ + ‖w - c‖ ^ 2 / (‖c‖ ^ 2 * ‖w‖)) := by
    dsimp [E]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg g)
    calc ‖(1 / c - zc) + (w - c) ^ 2 / (c ^ 2 * w)‖
        ≤ ‖1 / c - zc‖ + ‖(w - c) ^ 2 / (c ^ 2 * w)‖ := norm_add_le _ _
      _ = ‖1 / c - zc‖ + ‖w - c‖ ^ 2 / (‖c‖ ^ 2 * ‖w‖) := by
            rw [norm_div, norm_pow, norm_mul, norm_pow]
  linarith

/-- **Rule 5 (Symmetric Multiset Binary Split Covering Completeness)**. -/
theorem sym_multiset_binary_split_cover {α : Type*} {m : ℕ} (L R : Set α)
    (w : Fin m → α) (hw : ∀ i, w i ∈ L ∨ w i ∈ R) :
    ∃ (σ : Equiv.Perm (Fin m)) (n_left : ℕ), n_left ≤ m ∧
      (∀ i : Fin m, i.val < n_left → w (σ i) ∈ L) ∧
      (∀ i : Fin m, n_left ≤ i.val → w (σ i) ∈ R) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i => w i ∈ L)
  let n_left : ℕ := S.card
  have hn_le : n_left ≤ m := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  have hcard_c : Sᶜ.card = m - n_left := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eL : Fin n_left ≃ {i : Fin m // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [n_left])).symm
  let eR : Fin (m - n_left) ≃ {i : Fin m // i ∈ Sᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_c)).symm
  let eSum : Fin m ≃ Fin n_left ⊕ Fin (m - n_left) :=
    (finCongr (Nat.add_sub_of_le hn_le).symm).trans finSumFinEquiv.symm
  let ePart : {i : Fin m // i ∈ S} ⊕ {i : Fin m // i ∈ Sᶜ} ≃ Fin m :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by intro x; simp))).trans
      (Equiv.sumCompl (fun i : Fin m => i ∈ S))
  let σ : Equiv.Perm (Fin m) := (eSum.trans (Equiv.sumCongr eL eR)).trans ePart
  refine ⟨σ, n_left, hn_le, ?_, ?_⟩
  · intro i hi
    have h_in_S : σ i ∈ S := by
      dsimp [σ, eSum, ePart]
      have hsum : finSumFinEquiv.symm ((finCongr (Nat.add_sub_of_le hn_le).symm) i) =
          Sum.inl ⟨i.val, hi⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left, Fin.ext_iff]
      rw [hsum]
      simp
    exact (Finset.mem_filter.mp h_in_S).2
  · intro i hi
    have h_not_S : σ i ∉ S := by
      dsimp [σ, eSum, ePart]
      have hsub : i.val - n_left < m - n_left := by omega
      have hsum : finSumFinEquiv.symm ((finCongr (Nat.add_sub_of_le hn_le).symm) i) =
          Sum.inr ⟨i.val - n_left, hsub⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Fin.ext_iff]
        omega
      rw [hsum]
      have hmem := (eR ⟨i.val - n_left, hsub⟩).2
      simpa using Finset.mem_compl.mp hmem
    rcases hw (σ i) with hL | hR
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (σ i), hL⟩) h_not_S
    · exact hR

/-- **Rule 6 (Generalized McCormick Degree-2 Bilinear Envelope Soundness)**:
    For ANY `x_a, x_b ∈ [-1, 1]`, signs `s_a, s_b ∈ {-1, +1}`, interval value `c` with `|c| ≤ c_abs`,
    and relaxation weight `0 ≤ α ≤ s_a * s_b * c`:
      `-c_abs + α * (s_a * x_a + s_b * x_b) ≤ c * x_a * x_b`.
    Directly certifies the 112-term degree-2 bilinear tightening in `eval_p1_rigorous`! -/
theorem mccormick_bilinear_lb {xa xb c c_abs α sa sb : ℝ}
    (hxa : |xa| ≤ 1) (hxb : |xb| ≤ 1)
    (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1)
    (hc : |c| ≤ c_abs) (hα0 : 0 ≤ α) (hα : α ≤ sa * sb * c) :
    -c_abs + α * (sa * xa + sb * xb) ≤ c * xa * xb := by
  set u : ℝ := sa * xa
  set v : ℝ := sb * xb
  set sc : ℝ := sa * sb * c
  have hu : |u| ≤ 1 := by
    have hsa_abs : |sa| = 1 := by
      have : |sa| ^ 2 = 1 := by rw [sq_abs, hsa]
      nlinarith [abs_nonneg sa]
    dsimp [u]; rw [abs_mul, hsa_abs, one_mul]; exact hxa
  have hv : |v| ≤ 1 := by
    have hsb_abs : |sb| = 1 := by
      have : |sb| ^ 2 = 1 := by rw [sq_abs, hsb]
      nlinarith [abs_nonneg sb]
    dsimp [v]; rw [abs_mul, hsb_abs, one_mul]; exact hxb
  have hsc_le : sc ≤ c_abs := by
    have habs : |sc| = |c| := by
      have hsa_abs : |sa| = 1 := by
        have : |sa| ^ 2 = 1 := by rw [sq_abs, hsa]
        nlinarith [abs_nonneg sa]
      have hsb_abs : |sb| = 1 := by
        have : |sb| ^ 2 = 1 := by rw [sq_abs, hsb]
        nlinarith [abs_nonneg sb]
      dsimp [sc]; rw [abs_mul, abs_mul, hsa_abs, hsb_abs, one_mul, one_mul]
    exact le_trans (le_abs_self sc) (habs ▸ hc)
  have hprod : c * xa * xb = sc * u * v := by
    dsimp [sc, u, v]
    calc c * xa * xb = c * xa * xb * 1 * 1 := by ring
      _ = c * xa * xb * (sa ^ 2) * (sb ^ 2) := by rw [hsa, hsb]
      _ = sa * sb * c * (sa * xa) * (sb * xb) := by ring
  have huv : 0 ≤ 1 + u * v := by
    rcases abs_le.mp hu with ⟨hu1, hu2⟩
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    nlinarith
  have h1u : 0 ≤ 1 - u := by linarith [(abs_le.mp hu).2]
  have h1v : 0 ≤ 1 - v := by linarith [(abs_le.mp hv).2]
  have hid : sc + sc * u * v - α * (u + v) = (sc - α) * (1 + u * v) + α * (1 - u) * (1 - v) := by ring
  have hnn : 0 ≤ sc + sc * u * v - α * (u + v) := by
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith) huv) (mul_nonneg (mul_nonneg hα0 h1u) h1v)
  rw [hprod]
  linarith

/-- **Rule 7 (Exact Polar-Sector-in-Disk Containment Soundness)**:
    For any polar point `w = r * e^{i θ}` with `0 ≤ r0 ≤ r ≤ r1`, disk center `d = dx + i dy`,
    radius `dr ≥ 0`, and lower bound `proj_lo ≤ dx * cos θ + dy * sin θ`, if BOTH radial endpoints
    `r0` and `r1` satisfy `r_e^2 + (dx^2 + dy^2) - 2 * r_e * proj_lo ≤ dr^2`, then `‖w - d‖ ≤ dr`.
    Directly certifies `SafeDisks::pbox_in_disk` in `verifier/src/main.rs`! -/
theorem polar_sector_in_disk_sound {r0 r1 r θ dx dy dr proj_lo : ℝ}
    (hr0 : 0 ≤ r0) (hr_lo : r0 ≤ r) (hr_hi : r ≤ r1) (hdr : 0 ≤ dr)
    (hproj : proj_lo ≤ dx * Real.cos θ + dy * Real.sin θ)
    (he0 : r0 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r0 * proj_lo ≤ dr ^ 2)
    (he1 : r1 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r1 * proj_lo ≤ dr ^ 2) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((dx : ℂ) + Complex.I * (dy : ℂ))‖ ≤ dr := by
  have hr_nn : 0 ≤ r := le_trans hr0 hr_lo
  have hns : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((dx : ℂ) + Complex.I * (dy : ℂ))‖ ^ 2 =
      r ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r * (dx * Real.cos θ + dy * Real.sin θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hquad_le : r ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r * proj_lo ≤ dr ^ 2 := by
    by_cases h01 : r0 = r1
    · have hr_eq : r = r0 := le_antisymm (h01 ▸ hr_hi) hr_lo
      rw [hr_eq]; exact he0
    · have hlen : 0 < r1 - r0 := sub_pos.mpr (lt_of_le_of_ne (le_trans hr_lo hr_hi) h01)
      have hconv : (r1 - r0) * (r ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r * proj_lo) =
          (r1 - r) * (r0 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r0 * proj_lo) +
          (r - r0) * (r1 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r1 * proj_lo) -
          (r1 - r0) * (r - r0) * (r1 - r) := by ring
      have h1 : (r1 - r) * (r0 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r0 * proj_lo) ≤ (r1 - r) * dr ^ 2 :=
        mul_le_mul_of_nonneg_left he0 (by linarith)
      have h2 : (r - r0) * (r1 ^ 2 + (dx ^ 2 + dy ^ 2) - 2 * r1 * proj_lo) ≤ (r - r0) * dr ^ 2 :=
        mul_le_mul_of_nonneg_left he1 (by linarith)
      have h3 : 0 ≤ (r1 - r0) * (r - r0) * (r1 - r) := by
        exact mul_nonneg (mul_nonneg (le_of_lt hlen) (by linarith)) (by linarith)
      nlinarith
  have hns_le : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((dx : ℂ) + Complex.I * (dy : ℂ))‖ ^ 2 ≤ dr ^ 2 := by
    rw [hns]
    nlinarith
  nlinarith [norm_nonneg ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - ((dx : ℂ) + Complex.I * (dy : ℂ)))]

/-- **Rule 8 (Max-Modulus `Q_j` Grace-Walsh-Szego Collapse Soundness — Stage 1a-Q `SafeQBoxes`)**:
    For ANY `a ≠ 0` and ANY `w_other : Fin 7 → ℂ` whose ratios `u_k = w_other k / a` all lie in a
    closed disk `‖u_k - c_u‖ ≤ R_u` (`R_u > 0`), there exists a SINGLE point `u` in `‖u - c_u‖ ≤ R_u`
    such that:
      `252 * 10 * P1Form 10 (Fin.cons (1 / a) (fun i => w_other i / a)) =`
      `  (1260 - 2940*u + 4410*u^2 - 4410*u^3 + 2940*u^4 - 1260*u^5 + 315*u^6 - 35*u^7) +`
      `  (1 / a) * (-420 + 1470*u - 2646*u^2 + 2940*u^3 - 2100*u^4 + 945*u^5 - 245*u^6 + 28*u^7)`.
    Directly certifies `certify_safe_qbox` and `eval_qdiag_252_lb`! -/
theorem safe_qbox_max_modulus_gws_sound {a c_u : ℂ} {R_u : ℝ} (hRu : 0 < R_u)
    (w_other : Fin 7 → ℂ) (hu_disk : ∀ i : Fin 7, ‖w_other i / a - c_u‖ ≤ R_u) :
    ∃ u : ℂ, ‖u - c_u‖ ≤ R_u ∧
      (252 : ℂ) * 10 * P1Form 10 (Fin.cons (1 / a) (fun i => w_other i / a)) =
        (1260 - 2940 * u + 4410 * u ^ 2 - 4410 * u ^ 3 + 2940 * u ^ 4 - 1260 * u ^ 5 + 315 * u ^ 6 - 35 * u ^ 7) +
        (1 / a) * (-420 + 1470 * u - 2646 * u ^ 2 + 2940 * u ^ 3 - 2100 * u ^ 4 + 945 * u ^ 5 - 245 * u ^ 6 + 28 * u ^ 7) := by
  set c7 : ℕ → ℂ := fun m =>
    ((-1 : ℂ) ^ m / (((m + 1) * (m + 2) : ℕ) : ℂ)) +
    (1 / a) * ((-1 : ℂ) ^ (m + 1) / (((m + 2) * (m + 3) : ℕ) : ℂ))
  have hform : ∀ v : Fin 7 → ℂ, P1Form 10 (Fin.cons (1 / a) v) = symMultiaffine 7 c7 v := by
    intro v
    have hmul : (252 : ℂ) * 10 * P1Form 10 (Fin.cons (1 / a) v) = (252 : ℂ) * 10 * symMultiaffine 7 c7 v := by
      rw [exact_p1_deg10_integer_identity]
      have hgt8 : elemSym 7 v 8 = 0 := elemSym_eq_zero_of_lt 7 v 8 (by omega)
      have he0 : elemSym 7 v 0 = 1 := rfl
      rw [elemSym_cons 7 (1 / a) v 0, elemSym_cons 7 (1 / a) v 1, elemSym_cons 7 (1 / a) v 2,
          elemSym_cons 7 (1 / a) v 3, elemSym_cons 7 (1 / a) v 4, elemSym_cons 7 (1 / a) v 5,
          elemSym_cons 7 (1 / a) v 6, elemSym_cons 7 (1 / a) v 7, hgt8, he0]
      unfold symMultiaffine
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c7, he0]
      norm_num
      ring
    exact mul_left_cancel₀ (by norm_num : (252 : ℂ) * 10 ≠ 0) hmul
  rcases grace_walsh_szego_closedDisk (m := 7) (by omega) c_u hRu c7
      (fun i => w_other i / a) hu_disk with ⟨u, hu_mem, hgws⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [hform, hgws, ← hform, exact_Qdiag_deg10_integer_identity]

end DualSmaleN10
