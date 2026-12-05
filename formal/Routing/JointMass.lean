module
public import Routing.Events
@[expose] public section
namespace Cue.Routing
open MeasureTheory Real Set
noncomputable section

def bothBelow (a : ℝ) := coordinateBelow false a ∩ coordinateBelow true a

theorem both_measurable (a : ℝ) : MeasurableSet (bothBelow a) :=
  (below_measurable _ _).inter (below_measurable _ _)

theorem amplitudes {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) :
    let r := √(δ/(2-δ))
    commonAmplitude α δ = √α/√(1+r^2) ∧ privateAmplitude α δ = commonAmplitude α δ*r := by
  let r := √(δ/(2-δ))
  have hd : 0 < 2-δ := by linarith [hδ.2]
  have hr : r^2 = δ/(2-δ) := Real.sq_sqrt (div_nonneg hδ.1 hd.le)
  have ha : (commonAmplitude α δ)^2 = α*(2-δ)/2 := Real.sq_sqrt (by positivity)
  have hb : (privateAmplitude α δ)^2 = α*δ/2 := Real.sq_sqrt (by positivity [hδ.1])
  change commonAmplitude α δ = √α/√(1+r^2) ∧ privateAmplitude α δ = commonAmplitude α δ*r
  constructor
  · rw [eq_div_iff (by positivity)]
    apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    change (commonAmplitude α δ * √(1+r^2))^2 = (√α)^2
    rw [mul_pow,ha,Real.sq_sqrt (by positivity),Real.sq_sqrt hα.le,hr]
    field_simp
    ring
  · apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    change (privateAmplitude α δ)^2 = (commonAmplitude α δ*r)^2
    rw [mul_pow,ha,hb,hr]
    field_simp

theorem joint_mass (m a : ℝ) {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) :
    (pairLaw m (commonAmplitude α δ) (privateAmplitude α δ):Measure _).real (bothBelow a) =
    upperTail ((m-a)/√α) * rotatedRetention ((m-a)/√α) (√(δ/(2-δ))) := by
  let r := √(δ/(2-δ))
  let u := (m-a)/√α
  let v := √(1+r^2)
  let A := commonAmplitude α δ
  let B := privateAmplitude α δ
  have hA : 0 < A := by
    dsimp [A,commonAmplitude]
    exact sqrt_pos.mpr (div_pos (mul_pos hα (by linarith [hδ.2])) (by norm_num))
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨h1,h2⟩ := amplitudes hα hδ
  change A = √α / v at h1
  change B = A*r at h2
  have hu : u*v*A = m-a := by
    change (m-a)/√α*v*A = _
    rw [h1]
    field_simp
  have eq : fieldPair m A B ⁻¹' bothBelow a = jointEvent u r := by
    ext w
    change (m-A*w.2-B*w.1 < a ∧ m-A*w.2+B*w.1 < a) ↔
      (u < (w.2+r*w.1)/v ∧ u < (w.2-r*w.1)/v)
    rw [lt_div_iff₀ hv,lt_div_iff₀ hv,← mul_lt_mul_iff_right₀ hA (c := w.2+r*w.1),
      ← mul_lt_mul_iff_right₀ hA (c := w.2-r*w.1)]
    rw [mul_comm A (u*v),hu,mul_add,mul_sub,← mul_assoc,← h2]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  change ((normal.prod normal).map (fieldPair m A B)).real (bothBelow a) = upperTail u*rotatedRetention u r
  unfold Measure.real
  rw [Measure.map_apply (by unfold fieldPair; fun_prop) (both_measurable a),eq]
  have g := (div_eq_iff (tail_pos u).ne').mp (gaussian_pair_retention u r (sqrt_nonneg _))
  exact g.trans (mul_comm _ _)

theorem mixture_real {E : Type*} [MeasurableSpace E] (μ ν : ProbabilityMeasure E) (A : Set E) :
    (halfMixture μ ν:Measure _).real A = ((μ:Measure _).real A + (ν:Measure _).real A)/2 := by
  unfold Measure.real
  change (((2:ENNReal)⁻¹ • ((μ:Measure E)+(ν:Measure E))) A).toReal = _
  rw [smul_apply,smul_eq_mul,add_apply,ENNReal.toReal_mul,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [div_eq_inv_mul]

theorem branch_boundary (f : Family) {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) (r : Bool) (a : ℝ) :
    (branchLaw f α δ:Measure _) (frontier (coordinateBelow r a))=0 := by
  cases f with
  | ground | allStable => exact coordinate_boundary 1 hα hδ r a
  | fromRival =>
    change ((2:ENNReal)⁻¹ • ((_ : Measure FieldPair)+_)) _ = _
    simp [coordinate_boundary _ hα hδ]

theorem both_boundary (f : Family) {α δ : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) (a : ℝ) :
    (branchLaw f α δ:Measure _) (frontier (bothBelow a))=0 :=
  null_frontier_inter (branch_boundary f hα hδ false a) (branch_boundary f hα hδ true a)
end
end Cue.Routing
