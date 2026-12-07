module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.MetricSpace.Contracting

/-! Fourier synthesis and convolution for the stationary Swift–Hohenberg equation. -/

namespace SwiftHohenberg

@[expose] public def Problem (ρ : ℝ) (approx : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ContDiff ℝ 4 u ∧
    (∀ x, -(u x + 2 * iteratedDeriv 2 u x + iteratedDeriv 4 u x) +
      ρ * u x - u x ^ 3 = 0) ∧
    deriv u 0 = 0 ∧ deriv u Real.pi = 0 ∧
    iteratedDeriv 3 u 0 = 0 ∧ iteratedDeriv 3 u Real.pi = 0 ∧
    ∀ x ∈ Set.Icc 0 Real.pi, |u x - approx x| ≤ 0.00000000000172847

namespace Fourier

@[expose] public noncomputable def frequency (q k : ℤ) : ℝ := (q : ℝ) * k

@[expose] public noncomputable def cosineSeries (q : ℤ) (a : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, a k * Real.cos (frequency q k * x)

private theorem mode_deriv (n : ℕ) (a k : ℝ) :
    iteratedDeriv n (fun x => a * Real.cos (k * x)) =
      fun x => a * (k ^ n * iteratedDeriv n Real.cos (k * x)) := by
  funext x
  rw [iteratedDeriv_const_mul_field (f := fun y => Real.cos (k * y)),
    iteratedDeriv_comp_const_mul (Real.contDiff_cos.of_le le_top) k]

private theorem mode_deriv_bound (n : ℕ) (a k x : ℝ) :
    ‖iteratedDeriv n (fun y => a * Real.cos (k * y)) x‖ ≤ |a| * |k| ^ n := by
  rw [mode_deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one n (k * x))
        (pow_nonneg (abs_nonneg k) n)) (abs_nonneg a)

private theorem mode_deriv_two (a k x : ℝ) :
    iteratedDeriv 2 (fun y => a * Real.cos (k * y)) x = -(k ^ 2 * (a * Real.cos (k * x))) := by
  rw [mode_deriv, show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_cos]
  simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, pow_one]
  ring

private theorem mode_deriv_four (a k x : ℝ) :
    iteratedDeriv 4 (fun y => a * Real.cos (k * y)) x = k ^ 4 * (a * Real.cos (k * x)) := by
  rw [mode_deriv, show (4 : ℕ) = 2 * 2 from rfl, Real.iteratedDeriv_even_cos]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
  ring

private theorem mode_odd_boundary (n : ℕ) (k : ℤ) (a x : ℝ)
    (hx : x = 0 ∨ x = Real.pi) :
    iteratedDeriv (2 * n + 1) (fun y => a * Real.cos ((k : ℝ) * y)) x = 0 := by
  rcases hx with rfl | rfl <;>
    simp only [mode_deriv, Real.iteratedDeriv_odd_cos, Pi.mul_apply, mul_zero,
      Real.sin_zero, Real.sin_int_mul_pi]

section FourierSeries

variable (q : ℤ) {a : ℤ → ℝ}
variable (ha : ∀ n : ℕ, n ≤ 4 → Summable (fun k : ℤ => |a k| * |frequency q k| ^ n))

private theorem mode_contDiff (a k : ℝ) : ContDiff ℝ 4 (fun x => a * Real.cos (k * x)) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

include ha

private theorem series_contDiff : ContDiff ℝ 4 (cosineSeries q a) :=
  contDiff_tsum (fun k => mode_contDiff (a k) (frequency q k))
    (fun n hn => ha n (by exact_mod_cast hn))
    (fun n k x _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact mode_deriv_bound ..)

private theorem series_iteratedDeriv (n : ℕ) (hn : n ≤ 4) (x : ℝ) :
    iteratedDeriv n (cosineSeries q a) x =
      ∑' k : ℤ, iteratedDeriv n (fun y => a k * Real.cos (frequency q k * y)) x := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  unfold cosineSeries
  rw [iteratedFDeriv_tsum_apply (k := n) (fun k : ℤ => mode_contDiff (a k) (frequency q k))
    (fun n hm => ha n (by exact_mod_cast hm))
    (fun n k y _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact mode_deriv_bound ..)
    (by exact_mod_cast hn)]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ
    (fun _ => 1)).map_tsum (L := SummationFilter.unconditional ℤ) (f := fun k : ℤ =>
      iteratedFDeriv ℝ n (fun y => a k * Real.cos (frequency q k * y)) x)
    (.of_norm_bounded (ha n hn) (fun k => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact mode_deriv_bound n (a k) (frequency q k) x))

private theorem series_deriv_summable (n : ℕ) (hn : n ≤ 4) (x : ℝ) :
    Summable (fun k : ℤ => iteratedDeriv n (fun y => a k * Real.cos (frequency q k * y)) x) :=
  .of_norm_bounded (ha n hn) (fun k => mode_deriv_bound n (a k) (frequency q k) x)

private theorem series_linear (ρ x : ℝ) :
    -(cosineSeries q a x + 2 * iteratedDeriv 2 (cosineSeries q a) x +
      iteratedDeriv 4 (cosineSeries q a) x) + ρ * cosineSeries q a x =
      cosineSeries q (fun k => (ρ - (1 - frequency q k ^ 2) ^ 2) * a k) x := by
  rw [series_iteratedDeriv q ha 2 (by decide), series_iteratedDeriv q ha 4 (by decide)]
  unfold cosineSeries
  have h₀ := series_deriv_summable q ha 0 (by decide) x
  simp only [iteratedDeriv_zero] at h₀
  have h₂ := series_deriv_summable q ha 2 (by decide) x
  have h₄ := series_deriv_summable q ha 4 (by decide) x
  rw [← h₂.tsum_mul_left, ← h₀.tsum_add (h₂.mul_left 2),
    ← (h₀.add (h₂.mul_left 2)).tsum_add h₄, ← tsum_neg, ← h₀.tsum_mul_left,
    ← ((h₀.add (h₂.mul_left 2)).add h₄).neg.tsum_add (h₀.mul_left ρ)]
  apply tsum_congr
  intro k
  rw [mode_deriv_two, mode_deriv_four]
  ring

private theorem series_odd_boundary (n : ℕ) (hn : 2 * n + 1 ≤ 4) (x : ℝ)
    (hx : x = 0 ∨ x = Real.pi) :
    iteratedDeriv (2 * n + 1) (cosineSeries q a) x = 0 := by
  rw [series_iteratedDeriv q ha _ hn]
  have h (k : ℤ) : iteratedDeriv (2 * n + 1)
      (fun y => a k * Real.cos (frequency q k * y)) x = 0 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, frequency] using mode_odd_boundary n (q * k) (a k) x hx
  simp only [h, tsum_zero]

end FourierSeries

/-- A Fourier-series solution with a summable fourth moment solves the classical problem. -/
public theorem problem_of_cosineSeries (q : ℤ) {ρ : ℝ} {a : ℤ → ℝ} {approx : ℝ → ℝ}
    (ha : ∀ n : ℕ, n ≤ 4 → Summable (fun k : ℤ => |a k| * |frequency q k| ^ n))
    (heq : ∀ x, cosineSeries q (fun k => (ρ - (1 - frequency q k ^ 2) ^ 2) * a k) x =
      cosineSeries q a x ^ 3)
    (happrox : ∀ x ∈ Set.Icc 0 Real.pi,
      |cosineSeries q a x - approx x| ≤ 0.00000000000172847) :
    Problem ρ approx := by
  refine ⟨cosineSeries q a, series_contDiff q ha, fun x => ?_, ?_, ?_, ?_, ?_, happrox⟩
  · exact sub_eq_zero.mpr ((series_linear q ha ρ x).trans (heq x))
  · rw [← iteratedDeriv_one]; exact series_odd_boundary q ha 0 (by decide) 0 (Or.inl rfl)
  · rw [← iteratedDeriv_one]; exact series_odd_boundary q ha 0 (by decide) Real.pi (Or.inr rfl)
  · exact series_odd_boundary q ha 1 (by decide) 0 (Or.inl rfl)
  · exact series_odd_boundary q ha 1 (by decide) Real.pi (Or.inr rfl)

open scoped NNReal ENNReal

public abbrev L1 := lp (fun _ : ℤ => ℝ) 1

public theorem norm_eq_sum (a : L1) : ‖a‖ = ∑' k, |a k| := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

public theorem abs_summable (a : L1) : Summable (fun k => |a k|) := by
  simpa [Real.norm_eq_abs] using (lp.memℓp a).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

private def shiftIndex (j : ℤ) : ℤ ≃ ℤ where
  toFun k := k - j
  invFun k := k + j
  left_inv := by intro k; simp
  right_inv := by intro k; simp

public noncomputable def shift (j : ℤ) (a : L1) : L1 :=
  ⟨fun k => a (k - j), memℓp_gen (by
    simpa [Real.norm_eq_abs, shiftIndex, Function.comp_def] using
      ((shiftIndex j).summable_iff.mpr (abs_summable a)))⟩

public theorem shift_apply (j k : ℤ) (a : L1) : shift j a k = a (k - j) := by rfl

private theorem norm_shift (j : ℤ) (a : L1) : ‖shift j a‖ = ‖a‖ := by
  simpa only [norm_eq_sum, shift_apply, shiftIndex, Equiv.coe_fn_mk] using
    (shiftIndex j).tsum_eq (fun k => |a k|)

private theorem summable_shifts (a b : L1) :
    Summable (fun j => ‖a j • shift j b‖) := by
  simpa only [norm_smul, Real.norm_eq_abs, norm_shift] using (abs_summable a).mul_right ‖b‖

public noncomputable def conv (a b : L1) : L1 := ∑' j, a j • shift j b

scoped infixl:70 " ⋆ " => conv

public theorem conv_apply (a b : L1) (k : ℤ) :
    (a ⋆ b) k = ∑' j, a j * b (k - j) := by
  exact (lp.evalCLM ℝ (E := fun _ : ℤ => ℝ) (p := 1) k).map_tsum
    (summable_shifts a b).of_norm

public theorem norm_conv (a b : L1) : ‖a ⋆ b‖ ≤ ‖a‖ * ‖b‖ := by
  calc
    ‖a ⋆ b‖ ≤ ∑' j, ‖a j • shift j b‖ := norm_tsum_le_tsum_norm (summable_shifts a b)
    _ = ‖a‖ * ‖b‖ := by
      simp only [norm_smul, Real.norm_eq_abs, norm_shift, (abs_summable a).tsum_mul_right]
      rw [norm_eq_sum a]

public theorem conv_add_left (a b c : L1) : (a + b) ⋆ c = a ⋆ c + b ⋆ c := by
  simp only [conv, lp.coeFn_add, Pi.add_apply, add_smul,
    (summable_shifts a c).of_norm.tsum_add (summable_shifts b c).of_norm]

public theorem conv_smul_left (r : ℝ) (a b : L1) : (r • a) ⋆ b = r • (a ⋆ b) := by
  simp only [conv, lp.coeFn_smul, Pi.smul_apply, smul_assoc,
    (summable_shifts a b).of_norm.tsum_const_smul]

public theorem conv_comm (a b : L1) : a ⋆ b = b ⋆ a := by
  apply lp.ext
  funext k
  change (a ⋆ b) k = (b ⋆ a) k
  rw [conv_apply, conv_apply]
  let e : ℤ ≃ ℤ := ⟨fun j => k - j, fun j => k - j, by intro j; simp, by intro j; simp⟩
  calc
    (∑' j, a j * b (k - j)) = ∑' j, b (e j) * a (k - e j) := by
      simp only [e, Equiv.coe_fn_mk, sub_sub_cancel, mul_comm]
    _ = _ := e.tsum_eq (fun j => b j * a (k - j))

public theorem conv_add_right (a b c : L1) : a ⋆ (b + c) = a ⋆ b + a ⋆ c := by
  rw [conv_comm a, conv_add_left, conv_comm b, conv_comm c]

public theorem conv_sub_left (a b c : L1) : (a - b) ⋆ c = a ⋆ c - b ⋆ c := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    (conv_add_left a ((-1 : ℝ) • b) c).trans (congrArg (a ⋆ c + ·) (conv_smul_left (-1) b c))

public theorem conv_sub_right (a b c : L1) : a ⋆ (b - c) = a ⋆ b - a ⋆ c := by
  rw [conv_comm a, conv_sub_left, conv_comm b, conv_comm c]

public theorem conv_single (j : ℤ) (r : ℝ) (a : L1) :
    lp.single 1 j r ⋆ a = r • shift j a := by
  rw [conv, tsum_eq_single j]
  · rw [lp.single_apply_self]
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, zero_smul]

private theorem shift_conv (j : ℤ) (a b : L1) : shift j a ⋆ b = shift j (a ⋆ b) := by
  apply lp.ext
  funext k
  change (shift j a ⋆ b) k = shift j (a ⋆ b) k
  rw [shift_apply, conv_apply, conv_apply]
  calc
    (∑' i, shift j a i * b (k - i)) =
        ∑' i, a (shiftIndex j i) * b ((k - j) - shiftIndex j i) := by
      apply tsum_congr
      intro i
      rw [shift_apply]
      change a (i - j) * b (k - i) = a (i - j) * b (k - j - (i - j))
      rw [show k - j - (i - j) = k - i by omega]
    _ = _ := (shiftIndex j).tsum_eq (fun i => a i * b (k - j - i))

public noncomputable def convCLM (b : L1) : L1 →L[ℝ] L1 :=
  LinearMap.mkContinuous
    { toFun := fun a => a ⋆ b
      map_add' := fun a c => conv_add_left a c b
      map_smul' := fun r a => conv_smul_left r a b }
    ‖b‖ (fun a => by change ‖a ⋆ b‖ ≤ ‖b‖ * ‖a‖; rw [mul_comm]; exact norm_conv a b)

public theorem convCLM_apply (a b : L1) : convCLM b a = a ⋆ b := by rfl

public theorem conv_assoc (a b c : L1) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := by
  change convCLM c (∑' j, a j • shift j b) = ∑' j, a j • shift j (b ⋆ c)
  rw [(convCLM c).map_tsum (summable_shifts a b).of_norm]
  apply tsum_congr
  intro j
  rw [map_smul]
  change a j • (shift j b ⋆ c) = _
  rw [shift_conv]

public theorem conv_even {a b : L1}
    (ha : ∀ k, a (-k) = a k) (hb : ∀ k, b (-k) = b k) (k : ℤ) :
    (a ⋆ b) (-k) = (a ⋆ b) k := by
  rw [conv_apply, conv_apply]
  calc
    (∑' j, a j * b (-k - j)) = ∑' j, a (-j) * b (k - -j) := by
      apply tsum_congr
      intro j
      rw [ha]
      rw [show -k - j = -(k - -j) by omega, hb]
    _ = _ := (Equiv.neg ℤ).tsum_eq (fun j => a j * b (k - j))

public noncomputable def multiplier (m : ℤ → ℝ) (C : ℝ)
    (hm : ∀ k, |m k| ≤ C) : L1 →L[ℝ] L1 := by
  let ms (a : L1) : Summable (fun k => |m k * a k|) :=
    (abs_summable a).mul_left C |>.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm k) (abs_nonneg _))
  let act (a : L1) : L1 := ⟨fun k => m k * a k, memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using ms a)⟩
  refine LinearMap.mkContinuous
    { toFun := act
      map_add' := fun a b => lp.ext (funext fun k => mul_add (m k) (a k) (b k))
      map_smul' := fun r a => lp.ext (funext fun k => mul_left_comm (m k) r (a k)) }
    C (fun a => ?_)
  change ‖act a‖ ≤ C * ‖a‖
  rw [norm_eq_sum (act a), norm_eq_sum a, ← (abs_summable a).tsum_mul_left]
  exact (ms a).tsum_le_tsum (fun k => by
    change |m k * a k| ≤ C * |a k|
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm k) (abs_nonneg _))
    ((abs_summable a).mul_left C)

public theorem multiplier_apply (m : ℤ → ℝ) (C : ℝ)
    (hm : ∀ k, |m k| ≤ C) (a : L1) (k : ℤ) : multiplier m C hm a k = m k * a k := by rfl

public theorem norm_multiplier (m : ℤ → ℝ) (C : ℝ) (hm : ∀ k, |m k| ≤ C)
    (a : L1) : ‖multiplier m C hm a‖ ≤ C * ‖a‖ := by
  simp only [norm_eq_sum, multiplier_apply, abs_mul, ← (abs_summable a).tsum_mul_left]
  exact (((abs_summable a).mul_left C).of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg (m k)) (abs_nonneg (a k)))
    (fun k => mul_le_mul_of_nonneg_right (hm k) (abs_nonneg (a k)))).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (hm k) (abs_nonneg (a k)))
    ((abs_summable a).mul_left C)

private theorem summable_trig (a : L1) {f : ℤ → ℝ} (hf : ∀ k, |f k| ≤ 1) :
    Summable (fun k => ‖a k * f k‖) :=
  (abs_summable a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf k) (abs_nonneg (a k)))

private theorem summable_cos (q : ℤ) (a : L1) (x : ℝ) :
    Summable fun k => a k * Real.cos (frequency q k * x) :=
  (summable_trig a (fun k => Real.abs_cos_le_one (frequency q k * x))).of_norm

private theorem summable_sin (q : ℤ) (a : L1) (x : ℝ) :
    Summable fun k => a k * Real.sin (frequency q k * x) :=
  (summable_trig a (fun k => Real.abs_sin_le_one (frequency q k * x))).of_norm

public theorem norm_cosineSeries (q : ℤ) (a : L1) (x : ℝ) : ‖cosineSeries q a x‖ ≤ ‖a‖ := by
  refine (norm_tsum_le_tsum_norm (summable_trig a (fun k =>
    Real.abs_cos_le_one (frequency q k * x)))).trans ?_
  rw [norm_eq_sum]
  exact (summable_trig a (fun k => Real.abs_cos_le_one (frequency q k * x))).tsum_le_tsum (fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (frequency q k * x))
        (abs_nonneg (a k))) (abs_summable a)

public noncomputable def cosEval (q : ℤ) (x : ℝ) : L1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => cosineSeries q a x
      map_add' := fun a b => by
        simp only [cosineSeries, lp.coeFn_add, Pi.add_apply, add_mul,
          (summable_cos q a x).tsum_add (summable_cos q b x)]
      map_smul' := fun r a => by
        simp only [cosineSeries, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_assoc, (summable_cos q a x).tsum_mul_left] }
    1 (fun a => by change ‖cosineSeries q a x‖ ≤ 1 * ‖a‖; rw [one_mul]; exact norm_cosineSeries q a x)

private theorem sine_zero_of_even (q : ℤ) {a : L1} (ha : ∀ k, a (-k) = a k) (x : ℝ) :
    (∑' k, a k * Real.sin (frequency q k * x)) = 0 := by
  have h := (Equiv.neg ℤ).tsum_eq (fun k => a k * Real.sin (frequency q k * x))
  simp only [Equiv.neg_apply, ha, frequency, Int.cast_neg, mul_neg, neg_mul, Real.sin_neg, tsum_neg] at h
  unfold frequency
  linarith

private theorem cosineSeries_shift (q : ℤ) {a : L1} (ha : ∀ k, a (-k) = a k) (j : ℤ) (x : ℝ) :
    cosineSeries q (shift j a) x = Real.cos (frequency q j * x) * cosineSeries q a x := by
  unfold cosineSeries
  calc
    (∑' k, shift j a k * Real.cos (frequency q k * x)) =
        ∑' k, a k * Real.cos ((frequency q k + frequency q j) * x) := by
      convert (shiftIndex j).tsum_eq
        (fun k => a k * Real.cos ((frequency q k + frequency q j) * x)) using 1
      apply tsum_congr
      intro k
      simp [shift_apply, shiftIndex, frequency, Int.cast_sub, mul_sub]
    _ = _ := by
      simp only [add_mul, Real.cos_add, mul_sub, ← mul_assoc]
      rw [( (summable_cos q a x).mul_right _).tsum_sub ((summable_sin q a x).mul_right _),
        (summable_cos q a x).tsum_mul_right, (summable_sin q a x).tsum_mul_right,
        sine_zero_of_even q ha, zero_mul, sub_zero, mul_comm]

public theorem cosineSeries_conv (q : ℤ) (a b : L1) (hb : ∀ k, b (-k) = b k) (x : ℝ) :
    cosineSeries q (a ⋆ b) x = cosineSeries q a x * cosineSeries q b x := by
  change cosEval q x (∑' j, a j • shift j b) = _
  rw [(cosEval q x).map_tsum (summable_shifts a b).of_norm]
  simp only [map_smul, smul_eq_mul]
  change (∑' j, a j * cosineSeries q (shift j b) x) = _
  simp only [cosineSeries_shift q hb, ← mul_assoc, (summable_cos q a x).tsum_mul_right]
  rfl

public theorem cosEval_apply (q : ℤ) (x : ℝ) (a : L1) :
    cosEval q x a = cosineSeries q a x := by rfl

end Fourier
end SwiftHohenberg
