module
public import Routing.Gaussian
@[expose] public section
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace Cue.Routing
noncomputable section

theorem tail_nonneg (x : ℝ) : 0 ≤ upperTail x :=
  integral_nonneg (fun t => (density_strict_pos t).le)

theorem tail_strictAnti : StrictAnti upperTail :=
  strictAnti_of_deriv_neg fun x => by
    rw [(tail_derivative x).deriv]
    exact neg_lt_zero.mpr (density_strict_pos x)

theorem tail_pos (x : ℝ) : 0 < upperTail x :=
  (tail_nonneg (x+1)).trans_lt (tail_strictAnti (by linarith : x < x+1))

theorem density_formula (x : ℝ) : density x = (√(2*π))⁻¹ * exp (-(x^2)/2) := by
  simp [density,gaussianPDFReal]

theorem density_derivative (x : ℝ) : HasDerivAt density (-x*density x) x := by
  have h : HasDerivAt (fun y : ℝ => -(y^2)/2) (-x) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1 <;> simp; ring
  have h' := h.exp.const_mul (√(2*π))⁻¹
  rw [show density = fun t => (√(2*π))⁻¹ * exp (-(t^2)/2) from funext density_formula]
  convert h' using 1
  ring

theorem density_zero_atTop : Tendsto density atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul ((√(2*π))⁻¹)
  rw [show density = fun t => (√(2*π))⁻¹ * exp (-(t^2)/2) from funext density_formula]
  simpa [Function.comp_def,neg_div] using h

/-- Mills' leading equivalence for the actual standard normal tail. -/
theorem mills_ratio : Tendsto (fun x => upperTail x / (density x / x)) atTop (𝓝 1) := by
  let D := fun x : ℝ => -density x * (1+(x⁻¹)^2)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun u => density u/u) (D x) x := by
    convert (density_derivative x).div (hasDerivAt_id x) hx.ne' using 1 <;> try rfl
    dsimp [D]
    field_simp
    ring
  have dz : ∀ x : ℝ, D x ≠ 0 := by
    intro x
    dsimp [D]
    exact mul_ne_zero (neg_ne_zero.mpr (density_strict_pos x).ne') (by positivity)
  apply HasDerivAt.lhopital_zero_atTop (f' := fun x => -density x) (g' := D)
    (.of_forall tail_derivative) ((eventually_gt_atTop (0:ℝ)).mono hd) (.of_forall dz)
  · exact tendsto_integral_Ioi_zero (f := density) (μ := volume) tendsto_id
  · simpa [div_eq_mul_inv] using density_zero_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · have h := ((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)).inv₀ (by norm_num)
    have hp : Tendsto (fun x : ℝ => (1+x⁻¹^2)⁻¹) atTop (𝓝 1) := by simpa using h
    refine hp.congr' (.of_forall fun x => ?_)
    dsimp [D]
    field_simp [(density_strict_pos x).ne', show 1+x⁻¹^2 ≠ 0 by positivity]

end
end Cue.Routing
