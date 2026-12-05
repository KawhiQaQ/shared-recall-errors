module
public import Routing.ReferenceLLN
public import Routing.WeakLoad
@[expose] public section
namespace Cue.Routing
open Filter Set MeasureTheory ProbabilityTheory Real
open scoped Topology
noncomputable section

def coordinate (right : Bool) (z : FieldPair) := if right then z.ofLp.2 else z.ofLp.1

theorem coord_cont (r : Bool) : Continuous (coordinate r) := by
  cases r <;> unfold coordinate <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- Each coordinate of the possibly singular pair has the stated scalar normal law. -/
theorem coordinate_law (m : ℝ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1) (r : Bool) :
    ((pairLaw m (commonAmplitude α δ) (privateAmplitude α δ) : ProbabilityMeasure _):Measure _).map (coordinate r) =
    normal.map (fun x : ℝ => m-√α*x) := by
  let μ := pairLaw m (commonAmplitude α δ) (privateAmplitude α δ)
  apply Measure.ext_of_charFun
  funext t
  let v : FieldPair := if r then WithLp.toLp 2 ((0:ℝ),t) else WithLp.toLp 2 (t,(0:ℝ))
  have dot (z : FieldPair) : inner ℝ z v = t*coordinate r z := by
    cases r <;> simp [coordinate,v,WithLp.prod_inner_apply]
  have lhs : charFun ((μ:Measure _).map (coordinate r)) t = charFun μ v := by
    rw [charFun_apply_real,integral_map (coord_cont r).measurable.aemeasurable (by fun_prop),charFun_apply]
    simp_rw [dot]
    simp [mul_comm]
  rw [lhs,pairLaw_char_at_load m hα hδ v,charFun_apply_real,integral_map (by fun_prop) (by fun_prop)]
  have fact (x : ℝ) : Complex.exp (↑(t*(m-√α*x))*Complex.I) =
      phase (m*t)*phase ((-t*√α)*x) := by
    have eq : t*(m-√α*x) = m*t+(-t*√α)*x := by ring
    rw [eq,← phase_add]
    simp [phase,mul_comm]
  simp only [← Complex.ofReal_mul]
  simp_rw [fact]
  rw [integral_const_mul,normal_fourier,mul_pow,Real.sq_sqrt hα]
  cases r <;> simp [v] <;> ring_nf <;> simp

def coordinateBelow (r : Bool) (a : ℝ) : Set FieldPair := coordinate r ⁻¹' Iio a

theorem below_measurable (r : Bool) (a : ℝ) : MeasurableSet (coordinateBelow r a) :=
  measurableSet_Iio.preimage (coord_cont r).measurable

theorem coordinate_boundary (m : ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) (r : Bool) (a : ℝ) :
    (pairLaw m (commonAmplitude α δ) (privateAmplitude α δ):Measure _) (frontier (coordinateBelow r a)) = 0 := by
  apply measure_mono_null ((coord_cont r).frontier_preimage_subset _)
  rw [frontier_Iio,← Measure.map_apply (coord_cont r).measurable (measurableSet_singleton a),
    coordinate_law m hα.le hδ,Measure.map_apply (by fun_prop) (measurableSet_singleton a)]
  have he : (fun x : ℝ => m-√α*x) ⁻¹' {a} = {(m-a)/√α} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,eq_div_iff (sqrt_pos.mpr hα).ne']
    constructor <;> intro hh <;> linarith [mul_comm x (√α)]
  rw [he]
  let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1:NNReal) ≠ 0)
  exact measure_singleton _

theorem coordinate_mass (m : ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) (r : Bool) (a : ℝ) :
    (pairLaw m (commonAmplitude α δ) (privateAmplitude α δ):Measure _).real (coordinateBelow r a) = upperTail ((m-a)/√α) := by
  unfold Measure.real coordinateBelow
  rw [← Measure.map_apply (coord_cont r).measurable measurableSet_Iio,coordinate_law m hα.le hδ,
    Measure.map_apply (by fun_prop) measurableSet_Iio]
  have he : (fun x : ℝ => m-√α*x) ⁻¹' Iio a = Ioi ((m-a)/√α) := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_Ioi,div_lt_iff₀ (sqrt_pos.mpr hα)]
    constructor <;> intro hh <;> linarith [mul_comm x (√α)]
  rw [he,gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:NNReal) ≠ 0)]
  exact ENNReal.toReal_ofReal (tail_nonneg _)

end
end Cue.Routing
