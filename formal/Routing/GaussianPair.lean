module
public import Routing.RoutingScale
@[expose] public section
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped Topology
namespace Cue.Routing
noncomputable section

abbrev normal : Measure ℝ := gaussianReal 0 1

def normalPair (r : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((v.2+r*v.1)/√(1+r^2),(v.2-r*v.1)/√(1+r^2))

def jointEvent (u r : ℝ) := {v | u < (normalPair r v).1 ∧ u < (normalPair r v).2}

theorem tail_zero : upperTail 0 = 1/2 := by
  have h : (∫ t : ℝ, density |t|) = 2*upperTail 0 := integral_comp_abs
  have even (t : ℝ) : density |t| = density t := by simp [density_formula]
  simp_rw [even] at h
  rw [integral_gaussianPDFReal_eq_one 0 (one_ne_zero : (1:NNReal) ≠ 0)] at h
  linarith

theorem kernel_zero (b : ℝ) : kernel b 0 = 1 := by simp [kernel,tail_zero]

theorem kernel_mem_unit {b c : ℝ} (hb : 0 ≤ b) : kernel b c ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (by norm_num) (tail_nonneg _)
  · have h := tail_strictAnti.antitone (mul_nonneg hb (sqrt_nonneg (c/2)))
    rw [tail_zero] at h
    change 2*_ ≤ _
    linarith

/-- The numerator is the joint exceedance probability under two independent
standard normals pushed through the correlated-pair map. -/
theorem gaussian_pair_retention (u r : ℝ) (hr : 0 ≤ r) :
    (normal.prod normal).real (jointEvent u r) / upperTail u = rotatedRetention u r := by
  let h := fun t : ℝ => u*√(1+r^2)+r*|t|
  have hs : MeasurableSet (jointEvent u r) := by
    unfold jointEvent normalPair
    change MeasurableSet ({v : ℝ×ℝ | u < (v.2+r*v.1)/√(1+r^2)} ∩
      {v : ℝ×ℝ | u < (v.2-r*v.1)/√(1+r^2)})
    apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop
  have fiber (t : ℝ) : Prod.mk t ⁻¹' jointEvent u r = Ioi (h t) := by
    ext x
    change (u < (x+r*t)/√(1+r^2) ∧ u < (x-r*t)/√(1+r^2)) ↔ _
    rw [lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
    change _ ↔ u*√(1+r^2)+r*|t| < x
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      constructor
      · rintro ⟨h1,h2⟩
        linarith
      · intro hh
        constructor <;> nlinarith [mul_nonneg hr ht]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      constructor
      · rintro ⟨h1,h2⟩
        linarith
      · intro hh
        constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge ht)]
  have hc : Continuous upperTail := continuous_iff_continuousAt.mpr fun x => (tail_derivative x).continuousAt
  have hm : Measurable (fun t => upperTail (h t)) := (hc.comp (by dsimp [h]; fun_prop)).measurable
  have joint : (normal.prod normal).real (jointEvent u r) = ∫ t : ℝ, density t * upperTail (h t) := by
    unfold Measure.real
    rw [Measure.prod_apply hs]
    simp_rw [fiber,gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:NNReal) ≠ 0)]
    change (∫⁻ t, ENNReal.ofReal (upperTail (h t)) ∂normal).toReal = _
    rw [← integral_toReal (hm.ennreal_ofReal.aemeasurable) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (tail_nonneg _)]
    exact integral_gaussianReal_eq_integral_smul one_ne_zero
  rw [joint,← integral_div]
  have even (x : ℝ) : density |x| = density x := by simp [density_formula]
  have he (t : ℝ) : density t*upperTail (h t)/upperTail u =
      (fun x => density x*(upperTail (u*√(1+r^2)+r*x)/upperTail u)) |t| := by
    dsimp only
    rw [even]
    dsimp [h]
    ring
  simp_rw [he]
  exact integral_comp_abs (f := fun x => density x*(upperTail (u*√(1+r^2)+r*x)/upperTail u))

end
end Cue.Routing
