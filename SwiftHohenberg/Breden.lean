module

public import SwiftHohenberg.Fourier
import SwiftHohenberg.Breden.Certificate
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.IntervalCases

/-! The original steady state in Breden's Theorem 1.3.7 at ρ = 500. -/

namespace SwiftHohenberg.Breden

open SwiftHohenberg.Fourier
open scoped SwiftHohenberg.Fourier NNReal ENNReal


private abbrev IsEven (a : L1) := ∀ k : ℤ, a (-k) = a k

private theorem at_natAbs {a : L1} (ha : IsEven a) (k : ℤ) : a (k.natAbs : ℤ) = a k := by
  rcases le_or_gt 0 k with h | h
  · rw [Int.natAbs_of_nonneg h]
  · have e : (k.natAbs : ℤ) = -k := by omega
    rw [e, ha k]

private theorem eval_apply (k : ℤ) (a : L1) : lp.evalCLM ℝ _ 1 k a = a k := rfl

private noncomputable def basis (j : ℕ) : L1 :=
  lp.single 1 (j : ℤ) 1 + if j = 0 then 0 else lp.single 1 (-(j : ℤ)) 1

private theorem basis_apply (j : ℕ) (k : ℤ) : basis j k = if k.natAbs = j then 1 else 0 := by
  have h : k.natAbs = j ↔ k = (j : ℤ) ∨ k = -(j : ℤ) := by omega
  by_cases hj : j = 0
  · subst j
    simp [basis, Pi.single_apply, Int.natAbs_eq_zero]
  · by_cases hp : k = (j : ℤ)
    · have hn : k ≠ -(j : ℤ) := by omega
      simp [basis, hj, hp]
    · by_cases hn : k = -(j : ℤ)
      · simp [basis, hj, hn]
      · simp [basis, hj, h, hp, hn]

private theorem basis_even (j : ℕ) : IsEven (basis j) := fun k => by
  simp only [basis_apply, Int.natAbs_neg]

private theorem basis_norm (j : ℕ) : ‖basis j‖ ≤ (Certificate.w j : ℝ) := by
  unfold basis Certificate.w
  split
  · simp [lp.norm_single (zero_lt_one : (0 : ℝ≥0∞) < 1)]
  · simpa [lp.norm_single (zero_lt_one : (0 : ℝ≥0∞) < 1), one_add_one_eq_two] using
      (norm_add_le (lp.single (E := fun _ : ℤ => ℝ) 1 (j : ℤ) 1) (lp.single 1 (-(j : ℤ)) 1))

private theorem weight_nonneg (j : ℕ) : 0 ≤ (Certificate.w j : ℝ) := by
  unfold Certificate.w
  split <;> norm_num

private noncomputable def column (n : ℕ) (f : ℕ → ℝ) : L1 :=
  ∑ j ∈ Finset.range (n + 1), f j • basis j

private theorem column_apply (n : ℕ) (f : ℕ → ℝ) (k : ℤ) :
    column n f k = if k.natAbs ≤ n then f k.natAbs else 0 := by
  change (lp.evalCLM ℝ _ 1 k) (column n f) = _
  rw [column, map_sum]
  simp only [map_smul, eval_apply, smul_eq_mul, basis_apply]
  by_cases h : k.natAbs ≤ n
  · rw [Finset.sum_eq_single_of_mem k.natAbs (Finset.mem_range.mpr (by omega))]
    · simp [h]
    · intro j _ hj
      have hh : k.natAbs ≠ j := hj.symm
      simp [hh]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero (fun j hj => by
      have : k.natAbs ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [this])

private theorem column_even (n : ℕ) (f : ℕ → ℝ) : IsEven (column n f) := fun k => by
  simp only [column_apply, Int.natAbs_neg]

private theorem column_norm (n : ℕ) (f : ℕ → ℝ) :
    ‖column n f‖ ≤ ∑ k ∈ Finset.range (n + 1), (Certificate.w k : ℝ) * |f k| := by
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (basis_norm _) (abs_nonneg _)

private theorem column_eq (a : L1) (ha : IsEven a) {n : ℕ}
    (hs : ∀ k : ℤ, n < k.natAbs → a k = 0) :
    column n (fun k => a (k : ℤ)) = a := by
  apply lp.ext
  funext k
  change column n (fun j => a (j : ℤ)) k = a k
  rw [column_apply]
  split
  · exact at_natAbs ha k
  · exact (hs k (by omega)).symm

private theorem abs_summable_nat (a : L1) : Summable (fun j : ℕ => |a (j : ℤ)|) :=
  (abs_summable a).comp_injective Int.ofNat_injective

private theorem summable_weight (a : L1) :
    Summable (fun j : ℕ => (Certificate.w j : ℝ) * |a (j : ℤ)|) := by
  apply ((abs_summable_nat a).mul_left 2).of_nonneg_of_le (fun k =>
    mul_nonneg (weight_nonneg k) (abs_nonneg _))
  intro k
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold Certificate.w
  split <;> norm_num

private theorem even_norm (a : L1) (ha : IsEven a) :
    ‖a‖ = ∑' j : ℕ, (Certificate.w j : ℝ) * |a (j : ℤ)| := by
  rw [norm_eq_sum, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k => by rw [ha k]) (abs_summable a),
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => |a (j : ℤ)|), (summable_weight a).tsum_eq_zero_add]
  have hs : Summable (fun j : ℕ => |a ((j + 1 : ℕ) : ℤ)|) :=
    (abs_summable_nat a).comp_injective Nat.succ_injective
  simp only [Certificate.w, ite_true, Int.cast_one, one_mul, Nat.add_one_ne_zero, ite_false,
    Int.cast_ofNat, two_nsmul]
  rw [← two_mul, hs.tsum_mul_left 2]
  rfl

private theorem summable_basis (a : L1) :
    Summable (fun j : ℕ => ‖a (j : ℤ) • basis j‖) :=
  (summable_weight a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (basis_norm _) (abs_nonneg _))

private theorem basis_expansion (a : L1) (ha : IsEven a) :
    (∑' j : ℕ, a (j : ℤ) • basis j) = a := by
  apply lp.ext
  funext k
  change (lp.evalCLM ℝ _ 1 k) (∑' j : ℕ, a (j : ℤ) • basis j) = a k
  rw [(lp.evalCLM ℝ _ 1 k).map_tsum (summable_basis a).of_norm]
  simp only [map_smul, eval_apply, basis_apply, smul_eq_mul]
  rw [tsum_eq_single k.natAbs]
  · simpa only [ite_true, mul_one] using at_natAbs ha k
  · intro j hj
    simp [Ne.symm hj]

private theorem even_op_norm (T : L1 →L[ℝ] L1) {K : ℝ} {a : L1} (ha : IsEven a)
    (h : ∀ k : ℕ, ‖T (basis k)‖ ≤ K * (Certificate.w k : ℝ)) :
    ‖T a‖ ≤ K * ‖a‖ := by
  have hg (k : ℕ) : ‖a (k : ℤ) • T (basis k)‖ ≤ K * ((Certificate.w k : ℝ) * |a (k : ℤ)|) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |a (k : ℤ)| * (K * (Certificate.w k : ℝ)) :=
        mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)
      _ = _ := by ring
  have hs := (summable_weight a).mul_left K
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  have hT : T a = ∑' k : ℕ, a (k : ℤ) • T (basis k) := by
    conv_lhs => rw [← basis_expansion a ha]
    rw [T.map_tsum (summable_basis a).of_norm]
    simp only [map_smul]
  rw [hT, even_norm a ha, ← (summable_weight a).tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hg hs)

private theorem basis_product (a : L1) (j : ℕ) (k : ℤ) :
    (basis j ⋆ a) k = a (k - (j : ℤ)) + if j = 0 then 0 else a (k + j) := by
  unfold basis
  by_cases h : j = 0
  · rw [ite_eq_left h, add_zero, conv_single]
    simp [h, shift_apply]
  · rw [ite_eq_right h, conv_add_left, conv_single, conv_single]
    simp [shift_apply, sub_neg_eq_add, h]

private theorem column_product (n : ℕ) (f : ℕ → ℝ) (a : L1) (k : ℤ) :
    (column n f ⋆ a) k =
      ∑ j ∈ Finset.range (n + 1), f j * (a (k - (j : ℤ)) + if j = 0 then 0 else a (k + j)) := by
  change (lp.evalCLM ℝ _ 1 k) (column n f ⋆ a) = _
  rw [← convCLM_apply, column, map_sum, map_sum]
  simp only [map_smul, eval_apply, smul_eq_mul, convCLM_apply, basis_product]

private noncomputable def intColumn (n : ℕ) (f : ℕ → ℤ) (d : ℤ) : L1 :=
  column n (fun k => (f k : ℝ) / d)

private theorem intColumn_apply (n : ℕ) (f : ℕ → ℤ) (d : ℤ) (k : ℤ)
    (hf : ∀ j > n, f j = 0) : intColumn n f d k = (f k.natAbs : ℝ) / d := by
  rw [intColumn, column_apply]
  split
  · rfl
  · simp [hf k.natAbs (by omega)]

private theorem intColumn_norm (n : ℕ) (f : ℕ → ℤ) (d : ℤ) (hd : 0 < d) :
    ‖intColumn n f d‖ ≤ ((Certificate.finiteNorm n f : ℤ) : ℝ) / d := by
  apply (column_norm ..).trans
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [Certificate.finiteNorm_eq_sum, Int.cast_sum, Int.cast_mul, Int.cast_abs, abs_div,
    abs_of_pos hd', mul_div_assoc, Finset.sum_div]
  rfl

private theorem int_conv_real {n : ℕ} {f g : ℕ → ℤ} {d e : ℤ} {a : L1}
    (ha : ∀ k : ℤ, a k = (g k.natAbs : ℝ) / e) (i : ℕ) :
    (intColumn n f d ⋆ a) (i : ℤ) = (Certificate.conv n f g i : ℝ) / ((d : ℝ) * e) := by
  rw [intColumn, column_product, Certificate.conv_eq_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [ha]
  simp only [Certificate.mulMode, Int.cast_add,
    Int.cast_ite, Int.cast_zero]
  by_cases h : j = 0
  · simp [h, div_mul_div_comm]
  · rw [ite_eq_right h, ite_eq_right h, ha]
    rw [show ((i : ℤ) + j).natAbs = i + j by omega]
    rw [← add_div, div_mul_div_comm]

private theorem u_outside (k : ℕ) (h : 50 < k) : Certificate.u k = 0 := by
  simp [Certificate.u, Certificate.packed, show ¬ k < 51 by omega]

private theorem sq_outside (k : ℕ) (h : 100 < k) : Certificate.sq k = 0 := by
  simp [Certificate.sq, Certificate.packed, show ¬ k < 101 by omega]

private theorem b_outside (k : ℕ) (h : Certificate.band < k) : Certificate.b k = 0 := by
  simp [Certificate.b, Certificate.packed, show ¬ k < 25 by exact Nat.not_lt.mpr h]

private theorem conv_outside {n m : ℕ} {f g : ℕ → ℤ}
    (hg : ∀ j > m, g j = 0) {k : ℕ} (hk : n + m < k) :
    Certificate.conv n f g k = 0 := by
  rw [Certificate.conv_eq_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  unfold Certificate.mulMode
  rw [hg _ (by omega), hg _ (by omega)]
  split <;> simp

private noncomputable def center : L1 := intColumn 50 Certificate.u Certificate.D

private noncomputable def square : L1 := intColumn 100 Certificate.sq (Certificate.D ^ 2)

private noncomputable def truncSquare : L1 :=
  intColumn Certificate.band Certificate.b Certificate.S

private theorem center_apply (k : ℤ) : center k = (Certificate.u k.natAbs : ℝ) / Certificate.D :=
  intColumn_apply _ _ _ _ u_outside

private theorem square_apply (k : ℤ) :
    square k = (Certificate.sq k.natAbs : ℝ) / (Certificate.D : ℝ) ^ 2 := by
  rw [← Int.cast_pow]
  exact intColumn_apply 100 Certificate.sq (Certificate.D ^ 2) k sq_outside

private theorem truncSquare_apply (k : ℤ) :
    truncSquare k = (Certificate.b k.natAbs : ℝ) / Certificate.S :=
  intColumn_apply _ _ _ _ b_outside

private theorem center_even : IsEven center := column_even _ _

private theorem square_even : IsEven square := column_even _ _

private theorem truncSquare_even : IsEven truncSquare := column_even _ _

private theorem norm_center : ‖center‖ ≤ 44 := by
  apply (intColumn_norm _ _ _ (by decide)).trans
  have h : (Certificate.finiteNorm 50 Certificate.u : ℝ) ≤ 44 * (Certificate.D : ℝ) := by
    exact_mod_cast Certificate.input_norm
  exact (div_le_iff₀ (by norm_num [Certificate.D])).2 h

private theorem center_squared : center ⋆ center = square := by
  apply lp.ext
  funext k
  change (center ⋆ center) k = square k
  rw [← at_natAbs (conv_even center_even center_even), ← at_natAbs square_even]
  let i := k.natAbs
  change (center ⋆ center) (i : ℤ) = square (i : ℤ)
  change (intColumn 50 Certificate.u Certificate.D ⋆ center) (i : ℤ) = _
  rw [int_conv_real center_apply, square_apply, Int.natAbs_natCast, sq]
  congr 2
  by_cases h : i ≤ 100
  · exact_mod_cast (Certificate.square_check ⟨i, by omega⟩).symm
  · rw [conv_outside u_outside (n := 50) (by omega), sq_outside i (by omega)]

private theorem norm_square_error : ‖(3 : ℝ) • square - truncSquare‖ ≤ 1 / 100 := by
  let f (j : ℕ) := 3 * Certificate.sq j * Certificate.S - Certificate.b j * Certificate.D ^ 2
  have hF : ∀ j > 100, f j = 0 := fun j hj => by
    simp [f, sq_outside j hj, b_outside j (by unfold Certificate.band; omega)]
  have h : (3 : ℝ) • square - truncSquare =
      intColumn 100 f (Certificate.S * Certificate.D ^ 2) := by
    apply lp.ext
    funext k
    change 3 * square k - truncSquare k = intColumn 100 f _ k
    rw [square_apply, truncSquare_apply, intColumn_apply _ _ _ _ hF]
    simp only [f, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
    field_simp [show (Certificate.D : ℝ) ≠ 0 by norm_num [Certificate.D],
      show (Certificate.S : ℝ) ≠ 0 by norm_num [Certificate.S]]
  rw [h]
  apply (intColumn_norm _ _ _ (by decide)).trans
  have hc : 100 * (Certificate.finiteNorm 100 f : ℝ) ≤
      (Certificate.S : ℝ) * (Certificate.D : ℝ) ^ 2 := by exact_mod_cast Certificate.square_error
  push_cast
  rw [div_le_iff₀ (by norm_num [Certificate.S, Certificate.D])]
  linarith

private noncomputable def cube (a : L1) : L1 := a ⋆ a ⋆ a

private theorem cube_even {a : L1} (ha : IsEven a) : IsEven (cube a) :=
  conv_even (conv_even ha ha) ha

private theorem cube_center (i : ℕ) :
    cube center (i : ℤ) =
      (Certificate.conv 50 Certificate.u Certificate.sq i : ℝ) / (Certificate.D : ℝ) ^ 3 := by
  rw [cube, conv_assoc, center_squared]
  have h := int_conv_real (d := Certificate.D) (e := Certificate.D ^ 2)
    (f := Certificate.u) (n := 50) (a := square) (g := Certificate.sq)
    (fun k => by simpa only [Int.cast_pow] using square_apply k) i
  rw [Int.cast_pow, show (Certificate.D : ℝ) * (Certificate.D : ℝ) ^ 2 =
    (Certificate.D : ℝ) ^ 3 by ring] at h
  exact h


private theorem eigen_lower {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    ((n : ℝ) ^ 2 - 1) ^ 2 - 500 ≤ -(Certificate.eigen j : ℝ) := by
  simp only [Certificate.eigen, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast, neg_sub]
  rw [← neg_sq (1 - (j : ℝ) ^ 2), neg_sub]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (n : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  gcongr

private theorem eigen_abs (k : ℕ) : 75 ≤ |(Certificate.eigen k : ℝ)| := by
  by_cases hk : 6 ≤ k
  · have h := eigen_lower (n := 6) (by decide) hk
    norm_num at h
    exact (by linarith : (75 : ℝ) ≤ -(Certificate.eigen k : ℝ)).trans (neg_le_abs _)
  · interval_cases k <;> norm_num [Certificate.eigen]

private theorem eigen_ne (k : ℕ) : (Certificate.eigen k : ℝ) ≠ 0 := by
  have h := eigen_abs k
  intro hz
  rw [hz, abs_zero] at h
  linarith

private noncomputable def inv (k : ℤ) : ℝ := (Certificate.eigen k.natAbs : ℝ)⁻¹
private noncomputable def invApprox (k : ℤ) : ℝ := (Certificate.invZ k.natAbs : ℝ) / Certificate.S

private theorem inv_bound (k : ℤ) : |inv k| ≤ 1 / 75 := by
  rw [inv, abs_inv, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (eigen_abs _)

private theorem inv_error (k : ℤ) : |inv k - invApprox k| ≤ 1 / 1000000 := by
  let j := k.natAbs
  by_cases h : j ≤ Certificate.cutoff
  · have hc : |(Certificate.S : ℝ) - (Certificate.invZ j : ℝ) * (Certificate.eigen j : ℝ)| *
        1000000 ≤ |(Certificate.eigen j : ℝ)| * Certificate.S := by
      exact_mod_cast Certificate.inverse_check ⟨j, by omega⟩
    have hs : 0 < (Certificate.S : ℝ) := by norm_num [Certificate.S]
    have he : inv k - invApprox k =
        ((Certificate.S : ℝ) - (Certificate.invZ j : ℝ) * Certificate.eigen j) /
          ((Certificate.S : ℝ) * Certificate.eigen j) := by
      unfold inv invApprox
      change (Certificate.eigen j : ℝ)⁻¹ - (Certificate.invZ j : ℝ) / Certificate.S = _
      field_simp [eigen_ne j, hs.ne']
    rw [he, abs_div, abs_mul, abs_of_pos hs, div_le_iff₀ (mul_pos hs (abs_pos.mpr (eigen_ne j)))]
    linarith
  · have hj : 41 ≤ j := by unfold Certificate.cutoff at h; omega
    have hz : Certificate.invZ j = 0 := ite_eq_right h
    have he := eigen_lower (n := 41) (by decide) hj
    norm_num at he
    have ha : (1000000 : ℝ) ≤ |(Certificate.eigen j : ℝ)| :=
      (by linarith : (1000000 : ℝ) ≤ -(Certificate.eigen j : ℝ)).trans (neg_le_abs _)
    have heq : invApprox k = 0 := by simp [invApprox, hz, ← show j = k.natAbs from rfl]
    rw [heq, sub_zero, inv, abs_inv, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ha

private theorem invApprox_bound (k : ℤ) : |invApprox k| ≤ 1 / 70 := by
  have h := abs_sub_abs_le_abs_sub (invApprox k) (inv k)
  rw [abs_sub_comm] at h
  linarith [inv_bound k, inv_error k]

private noncomputable def Dinv : L1 →L[ℝ] L1 := multiplier inv (1 / 75) inv_bound

private noncomputable def Dapprox : L1 →L[ℝ] L1 :=
  multiplier invApprox (1 / 70) invApprox_bound

private theorem Dinv_apply (a : L1) (k : ℤ) : Dinv a k = inv k * a k := multiplier_apply ..

private theorem Dapprox_apply (a : L1) (k : ℤ) :
    Dapprox a k = invApprox k * a k := multiplier_apply ..

private theorem norm_Dinv (a : L1) : ‖Dinv a‖ ≤ (1 / 75) * ‖a‖ := norm_multiplier ..

private theorem norm_Dapprox (a : L1) : ‖Dapprox a‖ ≤ (1 / 70) * ‖a‖ := norm_multiplier ..

private theorem norm_Derror (a : L1) : ‖Dinv a - Dapprox a‖ ≤ (1 / 1000000) * ‖a‖ := by
  have h : Dinv a - Dapprox a = multiplier (fun k => inv k - invApprox k) _ inv_error a := by
    apply lp.ext
    funext k
    change Dinv a k - Dapprox a k = _
    rw [Dinv_apply, Dapprox_apply, multiplier_apply, sub_mul]
  rw [h]
  exact norm_multiplier ..

private theorem Dinv_even {a : L1} (ha : IsEven a) : IsEven (Dinv a) := fun k => by
  simp only [Dinv_apply, inv, Int.natAbs_neg, ha]

private theorem Dapprox_even {a : L1} (ha : IsEven a) : IsEven (Dapprox a) := fun k => by
  simp only [Dapprox_apply, invApprox, Int.natAbs_neg, ha]

private noncomputable def equation (a : L1) : L1 := a - Dinv (cube a)

private theorem equation_even {a : L1} (ha : IsEven a) : IsEven (equation a) := fun k => by
  change a (-k) - Dinv (cube a) (-k) = _
  rw [ha, Dinv_even (cube_even ha)]
  rfl

private theorem equation_center (k : ℕ) :
    equation center (k : ℤ) =
      (Certificate.residual k : ℝ) / ((Certificate.eigen k : ℝ) * (Certificate.D : ℝ) ^ 3) := by
  change center (k : ℤ) - Dinv (cube center) (k : ℤ) = _
  rw [center_apply, Dinv_apply, cube_center]
  simp only [inv, Int.natAbs_natCast, Certificate.residual, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  have hd : (Certificate.D : ℝ) ≠ 0 := by norm_num [Certificate.D]
  field_simp [eigen_ne k, hd]

private theorem residual_outside (k : ℕ) (hk : 150 < k) : Certificate.residual k = 0 := by
  rw [Certificate.residual, conv_outside sq_outside (by omega), u_outside k (by omega)]
  simp

private theorem norm_equation_center : ‖equation center‖ ≤ 0.00000000000004 := by
  rw [even_norm _ (equation_even center_even), tsum_eq_sum (s := Finset.range 151)]
  · calc
      _ ≤ ∑ k ∈ Finset.range 151,
          (Certificate.w k : ℝ) * ((Certificate.entry Certificate.residualBounds k : ℝ) /
            Certificate.R) := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
        have hc : |(Certificate.residual k : ℝ)| * Certificate.R ≤
            (Certificate.entry Certificate.residualBounds k : ℝ) *
              (|(Certificate.eigen k : ℝ)| * (Certificate.D : ℝ) ^ 3) := by
          exact_mod_cast Certificate.residual_check ⟨k, Finset.mem_range.mp hk⟩
        have hD : 0 < (Certificate.D : ℝ) := by norm_num [Certificate.D]
        rw [equation_center, abs_div, abs_mul, abs_of_pos (pow_pos hD _)]
        exact (div_le_div_iff₀ (mul_pos (abs_pos.mpr (eigen_ne k)) (pow_pos hD _))
          (by norm_num [Certificate.R])).2 hc
      _ ≤ _ := by
        simp only [← mul_div_assoc, ← Finset.sum_div]
        have h : (∑ k ∈ Finset.range 151, (Certificate.w k : ℝ) *
            (Certificate.entry Certificate.residualBounds k : ℝ)) ≤ 40000 := by
          exact_mod_cast Certificate.residual_norm
        exact (div_le_iff₀ (by norm_num [Certificate.R])).2 (by norm_num [Certificate.R]; exact h)
  · intro k hk
    rw [equation_center, residual_outside k (by simp only [Finset.mem_range] at hk; omega)]
    simp


private theorem H_row_zero (i j : ℕ) (h : Certificate.head < i) : Certificate.H i j = 0 := by
  simp [Certificate.H, not_le.mpr h]

private theorem H_col_zero (i j : ℕ) (h : Certificate.head < j) : Certificate.H i j = 0 := by
  simp [Certificate.H, not_le.mpr h]

private noncomputable def headColumn (j : ℕ) : L1 :=
  intColumn Certificate.head (Certificate.H · j) Certificate.S

private theorem headColumn_apply (j : ℕ) (k : ℤ) :
    headColumn j k = (Certificate.H k.natAbs j : ℝ) / Certificate.S :=
  intColumn_apply _ _ _ _ (fun i hi => H_row_zero i j hi)

private theorem headColumn_zero (j : ℕ) (h : Certificate.head < j) : headColumn j = 0 := by
  apply lp.ext
  funext k
  change headColumn j k = 0
  simp [headColumn_apply, H_col_zero _ _ h]

private noncomputable def headMap : L1 →L[ℝ] L1 :=
  ∑ j ∈ Finset.range (Certificate.head + 1),
    (lp.evalCLM ℝ _ 1 (j : ℤ)).smulRight (headColumn j)

private theorem headMap_apply (a : L1) :
    headMap a = ∑ j ∈ Finset.range (Certificate.head + 1), a (j : ℤ) • headColumn j := by
  simp only [headMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    eval_apply]

private theorem headMap_basis (j : ℕ) : headMap (basis j) = headColumn j := by
  rw [headMap_apply]
  simp only [basis_apply, Int.natAbs_natCast]
  by_cases h : j ≤ Certificate.head
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro k _ hk
      simp [hk]
  · rw [headColumn_zero j (by omega)]
    exact Finset.sum_eq_zero (fun k hk => by
      have hk' := Finset.mem_range.mp hk
      have : k ≠ j := by omega
      simp [this])

private theorem headMap_even (a : L1) : IsEven (headMap a) := by
  intro k
  rw [headMap_apply]
  let t : L1 := ∑ j ∈ Finset.range (Certificate.head + 1), a (j : ℤ) • headColumn j
  change lp.evalCLM ℝ (fun _ : ℤ => ℝ) 1 (-k) t = lp.evalCLM ℝ (fun _ : ℤ => ℝ) 1 k t
  dsimp only [t]
  simp only [map_sum, map_smul, eval_apply, headColumn_apply, Int.natAbs_neg]

/-- Block preconditioner for the coefficient equation after dividing by the Fourier multiplier. -/
private noncomputable def preconditioner : L1 →L[ℝ] L1 := ContinuousLinearMap.id ℝ L1 + headMap

private theorem preconditioner_apply (a : L1) : preconditioner a = a + headMap a := rfl

private theorem preconditioner_even {a : L1} (ha : IsEven a) : IsEven (preconditioner a) := by
  intro k
  rw [preconditioner_apply]
  change a (-k) + headMap a (-k) = a k + headMap a k
  rw [ha, headMap_even]

private theorem norm_preconditioner {a : L1} (ha : IsEven a) :
    ‖preconditioner a‖ ≤ 6 * ‖a‖ := by
  apply even_op_norm _ ha
  intro j
  rw [preconditioner_apply, headMap_basis]
  by_cases hj : j ≤ Certificate.head
  · have hs : (Certificate.S : ℝ) ≠ 0 := by norm_num [Certificate.S]
    have h : basis j + headColumn j = intColumn Certificate.head (Certificate.B · j) Certificate.S := by
      apply lp.ext
      funext k
      change basis j k + headColumn j k = _
      rw [basis_apply, headColumn_apply, intColumn_apply _ _ _ _
        (fun i hi => by simp [Certificate.B, not_le.mpr hi])]
      by_cases hi : k.natAbs ≤ Certificate.head
      · simp only [Certificate.H, hi, hj, and_self, ite_true, Int.cast_sub, Int.cast_ite,
          Int.cast_zero]
        split <;> field_simp <;> ring
      · have hn : k.natAbs ≠ j := by omega
        simp [hn, hi, Certificate.H, Certificate.B]
    rw [h]
    apply (intColumn_norm _ _ _ (by decide)).trans
    rw [div_le_iff₀ (by norm_num [Certificate.S])]
    have hc : (Certificate.finiteNorm Certificate.head (Certificate.B · j) : ℝ) ≤
        6 * (Certificate.S : ℝ) * (Certificate.w j : ℝ) := by
      exact_mod_cast Certificate.preconditioner_check ⟨j, by omega⟩
    linarith
  · rw [headColumn_zero j (by omega), add_zero]
    exact (basis_norm j).trans (by linarith [weight_nonneg j])

private noncomputable def approximateDefect : L1 →L[ℝ] L1 :=
  -headMap + Dapprox.comp ((convCLM truncSquare).comp preconditioner)

private theorem approximateDefect_apply (a : L1) :
    approximateDefect a = -headMap a + Dapprox (preconditioner a ⋆ truncSquare) := by
  simp only [approximateDefect, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, convCLM_apply]

private theorem approximateDefect_even {a : L1} (ha : IsEven a) : IsEven (approximateDefect a) := by
  intro k
  rw [approximateDefect_apply]
  change -headMap a (-k) + Dapprox (preconditioner a ⋆ truncSquare) (-k) = _
  rw [headMap_even, Dapprox_even (conv_even (preconditioner_even ha) truncSquare_even)]
  rfl

private theorem mulMode_real (i j : ℕ) :
    (basis j ⋆ truncSquare) (i : ℤ) =
      (Certificate.mulMode Certificate.b i j : ℝ) / Certificate.S := by
  rw [basis_product, truncSquare_apply, Certificate.mulMode]
  push_cast
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right hj, ite_eq_right hj, truncSquare_apply]
    rw [show ((i : ℤ) + j).natAbs = i + j by omega, ← add_div]

private theorem approximateDefect_basis_nat (j i : ℕ) :
    approximateDefect (basis j) (i : ℤ) =
      (Certificate.defect i j : ℝ) / (Certificate.S : ℝ) ^ 3 := by
  rw [approximateDefect_apply]
  change -headMap (basis j) (i : ℤ) + Dapprox (preconditioner (basis j) ⋆ truncSquare) (i : ℤ) = _
  rw [Dapprox_apply, preconditioner_apply, headMap_basis, conv_add_left]
  change -headColumn j (i : ℤ) +
    invApprox (i : ℤ) * ((basis j ⋆ truncSquare) (i : ℤ) +
      (headColumn j ⋆ truncSquare) (i : ℤ)) = _
  have h : (headColumn j ⋆ truncSquare) (i : ℤ) = _ :=
    int_conv_real (n := Certificate.head) (f := (Certificate.H · j)) (d := Certificate.S)
      (g := Certificate.b) (e := Certificate.S) truncSquare_apply i
  rw [h, headColumn_apply, mulMode_real]
  simp only [Certificate.defect_eq, invApprox, Int.natAbs_natCast, Int.cast_add,
    Int.cast_mul, Int.cast_neg, Int.cast_pow]
  have hs : (Certificate.S : ℝ) ≠ 0 := by norm_num [Certificate.S]
  field_simp

private theorem defect_row_zero (i j : ℕ) (hi : Certificate.cutoff < i) :
    Certificate.defect i j = 0 := by
  have hi' : Certificate.head < i := by
    have : Certificate.head ≤ Certificate.cutoff := by decide
    omega
  simp [Certificate.defect_eq, H_row_zero _ _ hi', Certificate.invZ, not_le.mpr hi]

private theorem defect_col_zero (i j : ℕ) (hj : Certificate.cutoff + Certificate.band < j) :
    Certificate.defect i j = 0 := by
  by_cases hi : i ≤ Certificate.cutoff
  · have hj' : Certificate.head < j := by
      have : Certificate.head ≤ Certificate.cutoff := by decide
      omega
    have hm : Certificate.mulMode Certificate.b i j = 0 := by
      unfold Certificate.mulMode
      rw [b_outside _ (by omega), b_outside _ (by omega)]
      split <;> simp
    have hc : Certificate.conv Certificate.head (Certificate.H · j) Certificate.b i = 0 := by
      rw [Certificate.conv_eq_sum]
      simp [fun l => H_col_zero l j hj']
    rw [Certificate.defect_eq, H_col_zero _ _ hj', hm, hc]
    simp
  · exact defect_row_zero _ _ (by omega)

private theorem approximateDefect_basis (j : ℕ) :
    approximateDefect (basis j) =
        intColumn Certificate.cutoff (Certificate.defect · j) (Certificate.S ^ 3) := by
  apply lp.ext
  funext k
  change approximateDefect (basis j) k = _
  rw [← at_natAbs (approximateDefect_even (basis_even j)), approximateDefect_basis_nat]
  rw [← Int.cast_pow]
  exact (intColumn_apply Certificate.cutoff (Certificate.defect · j) (Certificate.S ^ 3) k
    (fun i hi => defect_row_zero i j hi)).symm

private theorem norm_approximateDefect {a : L1} (ha : IsEven a) :
    ‖approximateDefect a‖ ≤ (1 / 4) * ‖a‖ := by
  apply even_op_norm _ ha
  intro j
  rw [approximateDefect_basis]
  apply (intColumn_norm _ _ _ (by decide)).trans
  rw [div_le_iff₀ (by norm_num [Certificate.S])]
  by_cases hj : j ≤ Certificate.cutoff + Certificate.band
  · have hc : 4 * (Certificate.finiteNorm Certificate.cutoff (Certificate.defect · j) : ℝ) ≤
        (Certificate.w j : ℝ) * (Certificate.S : ℝ) ^ 3 := by
      exact_mod_cast Certificate.defect_check ⟨j, by omega⟩
    push_cast
    linarith
  · have hf : Certificate.finiteNorm Certificate.cutoff (Certificate.defect · j) = 0 := by
      simp [Certificate.finiteNorm_eq_sum, fun i => defect_col_zero i j (Nat.lt_of_not_ge hj)]
    rw [hf, Int.cast_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (weight_nonneg j)) (by norm_num [Certificate.S])

private noncomputable def linearDefect : L1 →L[ℝ] L1 :=
  -headMap + Dinv.comp ((convCLM ((3 : ℝ) • square)).comp preconditioner)

private theorem linearDefect_apply (a : L1) :
    linearDefect a = -headMap a + Dinv (preconditioner a ⋆ ((3 : ℝ) • square)) := by
  simp only [linearDefect, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, convCLM_apply]

private theorem norm_linearDefect {a : L1} (ha : IsEven a) :
    ‖linearDefect a‖ ≤ (1 / 3) * ‖a‖ := by
  let x := preconditioner a ⋆ ((3 : ℝ) • square)
  let y := preconditioner a ⋆ truncSquare
  have h : linearDefect a = approximateDefect a + (Dinv x - Dapprox x) + Dapprox (x - y) := by
    rw [linearDefect_apply, approximateDefect_apply, map_sub]
    change -headMap a + Dinv x = -headMap a + Dapprox y +
      (Dinv x - Dapprox x) + (Dapprox x - Dapprox y)
    abel
  have hs : ‖(3 : ℝ) • square‖ ≤ 3 * 44 ^ 2 := by
    rw [← center_squared, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    gcongr
    rw [sq]
    exact (norm_conv ..).trans (mul_le_mul norm_center norm_center (norm_nonneg _) (by norm_num))
  have hx : ‖x‖ ≤ (6 * ‖a‖) * (3 * 44 ^ 2) :=
    (norm_conv ..).trans (mul_le_mul (norm_preconditioner ha) hs (norm_nonneg _) (by positivity))
  have hy : ‖x - y‖ ≤ (6 * ‖a‖) * (1 / 100) := by
    dsimp only [x, y]
    rw [← conv_sub_right]
    exact (norm_conv ..).trans
      (mul_le_mul (norm_preconditioner ha) norm_square_error (norm_nonneg _) (by positivity))
  rw [h]
  apply (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (norm_approximateDefect ha) ((norm_Derror x).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))))
    ((norm_Dapprox (x - y)).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))) |>.trans
  linarith [norm_nonneg a]


private noncomputable def remainder (a : L1) : L1 := a ⋆ a ⋆ ((3 : ℝ) • center + a)

private theorem cube_expand (a : L1) :
    cube (center + a) = cube center + (3 : ℝ) • (center ⋆ center ⋆ a) + remainder a := by
  let p := center
  change (p + a) ⋆ (p + a) ⋆ (p + a) =
    p ⋆ p ⋆ p + (3 : ℝ) • (p ⋆ p ⋆ a) + a ⋆ a ⋆ ((3 : ℝ) • p + a)
  have h₁ : p ⋆ a ⋆ p = p ⋆ p ⋆ a := by rw [conv_assoc, conv_comm a p, ← conv_assoc]
  have h₂ : a ⋆ p ⋆ p = p ⋆ p ⋆ a := by rw [conv_comm a p, h₁]
  have h₃ : p ⋆ a ⋆ a = a ⋆ a ⋆ p := by rw [conv_assoc, conv_comm p]
  have h₄ : a ⋆ p ⋆ a = a ⋆ a ⋆ p := by rw [conv_comm a p, h₃]
  have three (w : L1) : (3 : ℝ) • w = w + w + w := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  simp only [conv_add_left, conv_add_right, h₁, h₂, h₃, h₄, three]
  abel

private theorem conv_sub_bound (a b c d : L1) :
    ‖a ⋆ b - c ⋆ d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  have h : a ⋆ b - c ⋆ d = (a - c) ⋆ b + c ⋆ (b - d) := by
    rw [conv_sub_left, conv_sub_right]
    abel
  rw [h]
  exact (norm_add_le ..).trans (add_le_add (norm_conv ..) (norm_conv ..))

private theorem norm_remainder_sub {a b : L1} (ha : ‖a‖ ≤ 1 / 1000) (hb : ‖b‖ ≤ 1 / 1000) :
    ‖remainder a - remainder b‖ ≤ ‖a - b‖ := by
  have hs : ‖b ⋆ b‖ ≤ (1 / 1000 : ℝ) ^ 2 := (norm_conv ..).trans (by rw [sq]; gcongr)
  have hp : ‖(3 : ℝ) • center + a‖ ≤ 133 := by
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (3 : ℝ))]
    linarith [norm_center]
  have hd : (3 : ℝ) • center + a - ((3 : ℝ) • center + b) = a - b := by abel
  have h : ‖a ⋆ a - b ⋆ b‖ ≤ (2 / 1000) * ‖a - b‖ := by
    apply (conv_sub_bound ..).trans
    have h₁ := mul_le_mul_of_nonneg_left ha (norm_nonneg (a - b))
    have h₂ := mul_le_mul_of_nonneg_right hb (norm_nonneg (a - b))
    linarith
  apply (conv_sub_bound (a ⋆ a) _ (b ⋆ b) _).trans
  rw [hd]
  calc
    _ ≤ ((2 / 1000) * ‖a - b‖) * 133 + (1 / 1000 : ℝ) ^ 2 * ‖a - b‖ := by gcongr
    _ ≤ _ := by linarith [norm_nonneg (a - b)]

private noncomputable def step (a : L1) : L1 :=
  a - equation (center + preconditioner a)

private theorem step_expand (a : L1) :
    step a = -equation center + linearDefect a + Dinv (remainder (preconditioner a)) := by
  have h : (3 : ℝ) • (square ⋆ preconditioner a) = preconditioner a ⋆ ((3 : ℝ) • square) := by
    rw [conv_comm (preconditioner a), conv_smul_left]
  rw [step, equation, cube_expand, center_squared, h, map_add, map_add, linearDefect_apply,
    equation, preconditioner_apply]
  abel

private theorem step_even {a : L1} (ha : IsEven a) : IsEven (step a) := by
  have h : IsEven (center + preconditioner a) := fun k => by
    change center (-k) + preconditioner a (-k) = center k + preconditioner a k
    rw [center_even, preconditioner_even ha]
  intro k
  change a (-k) - equation (center + preconditioner a) (-k) =
    a k - equation (center + preconditioner a) k
  rw [ha, equation_even h]

private noncomputable def radius : ℝ := 0.0000000000001

private def domain : Set L1 := {a | ‖a‖ ≤ radius ∧ IsEven a}

private theorem norm_step_sub {a b : L1} (ha : a ∈ domain) (hb : b ∈ domain) :
    ‖step a - step b‖ ≤ (1 / 2) * ‖a - b‖ := by
  have hab : IsEven (a - b) := fun k => by
    change a (-k) - b (-k) = a k - b k
    rw [show IsEven a from ha.2, show IsEven b from hb.2]
  have hp (c : L1) (hc : c ∈ domain) : ‖preconditioner c‖ ≤ 1 / 1000 :=
    (norm_preconditioner hc.2).trans (by
      have h : ‖c‖ ≤ 0.0000000000001 := hc.1
      linarith)
  have hn := norm_remainder_sub (hp a ha) (hp b hb)
  rw [← map_sub] at hn
  have h : step a - step b = linearDefect (a - b) +
      Dinv (remainder (preconditioner a) - remainder (preconditioner b)) := by
    rw [step_expand a, step_expand b, map_sub, map_sub]
    abel
  have hD := (norm_Dinv (remainder (preconditioner a) - remainder (preconditioner b))).trans
    (mul_le_mul_of_nonneg_left (hn.trans (norm_preconditioner hab)) (by norm_num))
  rw [h]
  exact (norm_add_le ..).trans ((add_le_add (norm_linearDefect hab) hD).trans (by
    linarith [norm_nonneg (a - b)]))

private theorem zero_mem : (0 : L1) ∈ domain := by norm_num [domain, radius, IsEven]

private theorem norm_step_zero : ‖step 0‖ ≤ 0.00000000000004 := by
  simpa only [step, map_zero, add_zero, zero_sub, norm_neg] using norm_equation_center

private theorem step_maps {a : L1} (ha : a ∈ domain) : step a ∈ domain := by
  refine ⟨?_, step_even ha.2⟩
  calc
    ‖step a‖ ≤ ‖step a - step 0‖ + ‖step 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (step a - step 0) (step 0)
    _ ≤ (1 / 2) * ‖a‖ + 0.00000000000004 :=
      add_le_add (by simpa only [sub_zero] using norm_step_sub ha zero_mem) norm_step_zero
    _ ≤ radius := by
      have h : ‖a‖ ≤ 0.0000000000001 := ha.1
      unfold radius
      linarith

private theorem domain_closed : IsClosed domain := by
  change IsClosed ({a : L1 | ‖a‖ ≤ radius} ∩ {a : L1 | ∀ k : ℤ, a (-k) = a k})
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  rw [show {a : L1 | ∀ k : ℤ, a (-k) = a k} =
        ⋂ k : ℤ, {a : L1 | a (-k) = a k} by ext a; simp]
  exact isClosed_iInter (fun k => isClosed_eq
    (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 1 (-k)).continuous
    (lp.evalCLM ℝ (fun _ : ℤ => ℝ) 1 k).continuous)

private theorem zero_of_equation : ∃ a : L1, IsEven a ∧ equation a = 0 ∧ ‖a - center‖ ≤ 6 * radius := by
  let f (w : domain) : domain := ⟨step w, step_maps w.2⟩
  have : CompleteSpace domain := domain_closed.isComplete.completeSpace_coe
  have hc : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    change dist (step a) (step b) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (a : L1) (b : L1)
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      norm_step_sub a.2 b.2
  obtain ⟨w, hw, _⟩ := hc.exists_fixedPoint ⟨0, zero_mem⟩ (edist_ne_top _ _)
  have h : step w = (w : L1) := congrArg Subtype.val hw.eq
  refine ⟨center + preconditioner w, ?_, ?_, ?_⟩
  · intro k
    change center (-k) + preconditioner w (-k) = center k + preconditioner w k
    rw [center_even, preconditioner_even w.2.2]
  · have he : (w : L1) - equation (center + preconditioner w) = w := h
    exact sub_eq_self.mp he
  · rw [add_sub_cancel_left]
    exact (norm_preconditioner w.2.2).trans (mul_le_mul_of_nonneg_left w.2.1 (by norm_num))

private theorem spectral {a : L1} (ha : equation a = 0) (k : ℤ) :
    (Certificate.eigen k.natAbs : ℝ) * a k = cube a k := by
  have hh := congrArg (fun b : L1 => b k) ha
  change a k - Dinv (cube a) k = 0 at hh
  rw [Dinv_apply, inv] at hh
  rw [sub_eq_zero.mp hh, ← mul_assoc, mul_inv_cancel₀ (eigen_ne _), one_mul]

private theorem eigen_real (k : ℤ) :
    (Certificate.eigen k.natAbs : ℝ) = 500 - (1 - frequency 1 k ^ 2) ^ 2 := by
  simp [Certificate.eigen, frequency, sq_abs]

private theorem moment_bound {j n : ℕ} (hj : 6 ≤ j) (hn : n ≤ 4) :
    (j : ℝ) ^ n ≤ 2 * |(Certificate.eigen j : ℝ)| := by
  have hj' : (6 : ℝ) ≤ j := by exact_mod_cast hj
  have hsq : 36 ≤ (j : ℝ) ^ 2 := by nlinarith [sq_nonneg ((j : ℝ) - 6)]
  have h := eigen_lower (n := 6) (by decide) hj
  norm_num at h
  apply (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ j) hn).trans
  rw [abs_of_neg (by linarith : (Certificate.eigen j : ℝ) < 0)]
  push_cast [Certificate.eigen]
  nlinarith [sq_nonneg ((j : ℝ) ^ 2 - 36)]

private theorem moments {a : L1} (ha : equation a = 0) (n : ℕ) (hn : n ≤ 4) :
    Summable (fun k : ℤ => |a k| * |frequency 1 k| ^ n) := by
  apply (((abs_summable a).mul_left ((6 : ℝ) ^ n)).add
    ((abs_summable (cube a)).mul_left 2)).of_nonneg_of_le (fun _ => by positivity)
  intro k
  change |a k| * |frequency 1 k| ^ n ≤ 6 ^ n * |a k| + 2 * |cube a k|
  have he : |frequency 1 k| = (k.natAbs : ℝ) := by simp [frequency]
  rw [he]
  by_cases hk : 6 ≤ k.natAbs
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ |a k| * (2 * |(Certificate.eigen k.natAbs : ℝ)|) :=
        mul_le_mul_of_nonneg_left (moment_bound hk hn) (abs_nonneg _)
      _ = 2 * |(Certificate.eigen k.natAbs : ℝ) * a k| := by rw [abs_mul]; ring
      _ = _ := by rw [spectral ha]
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [mul_comm]
    gcongr
    exact_mod_cast (show k.natAbs ≤ 6 by omega)

/-- The original floating-point entries are interpreted as their exact real values. -/
public noncomputable def ubar (j : Fin 51) : ℝ :=
  (Certificate.entry Certificate.coefficients j.val : ℝ) / Certificate.D

@[expose] public noncomputable def cosSum (a : Fin 51 → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-50 : ℤ) 50,
    if h : k.natAbs < 51 then a ⟨k.natAbs, h⟩ * Real.cos (k * x) else 0

private theorem cosSum_center (x : ℝ) : cosSum ubar x = cosineSeries 1 center x := by
  unfold cosSum cosineSeries
  rw [tsum_eq_sum (s := Finset.Icc (-50 : ℤ) 50)]
  · apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_Icc.mp hk
    have h : k.natAbs < 51 := by omega
    rw [dite_eq_left h, center_apply, Certificate.original_coefficients ⟨k.natAbs, h⟩]
    simp [ubar, frequency]
  · intro k hk
    rw [center_apply, u_outside k.natAbs (by
      simp only [Finset.mem_Icc] at hk
      omega)]
    simp

/-- Breden's original Theorem 1.3.7 at ρ = 500 with all 51 original coefficients. -/
public theorem breden_theorem_1_3_7 : Problem 500 (cosSum ubar) := by
  obtain ⟨a, ha, hzero, hdist⟩ := zero_of_equation
  refine problem_of_cosineSeries 1 (moments hzero) (fun x => ?_) (fun x _ => ?_)
  · have h : (fun k => (500 - (1 - frequency 1 k ^ 2) ^ 2) * a k) = ⇑(cube a) := by
      funext k
      rw [← eigen_real, spectral hzero]
    rw [h, cube, cosineSeries_conv 1 _ _ ha, cosineSeries_conv 1 _ _ ha]
    ring
  · rw [cosSum_center, ← Real.norm_eq_abs, ← cosEval_apply, ← cosEval_apply, ← map_sub,
      cosEval_apply]
    exact (norm_cosineSeries 1 (a - center) x).trans (hdist.trans (by norm_num [radius]))

#print axioms breden_theorem_1_3_7

end SwiftHohenberg.Breden
