module
public import Routing.Transfer
@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace Cue.Routing
noncomputable section

def uniformLaw (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  (Fintype.card Ω : ENNReal)⁻¹ • Measure.count

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (uniformLaw Ω) where
  measure_univ := by
    simp [uniformLaw]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem finite_event {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (A : Ω → Prop) [DecidablePred A] :
    (uniformLaw Ω).real {w | A w} = ((univ.filter A).card:ℝ)/Fintype.card Ω := by
  classical
  have he : {w | A w} = (univ.filter A : Finset Ω) := by ext; simp
  rw [he]
  unfold Measure.real uniformLaw
  rw [smul_apply,smul_eq_mul,Measure.count_apply_finset]
  simp [div_eq_mul_inv,mul_comm]

theorem disorder_probability {n p} (A : Disorder n p → Prop) :
    (uniformLaw (Disorder n p)).real {w | A w} = prob A := by
  classical
  exact finite_event A

theorem uniform_integral {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Ω → E) [CompleteSpace E] :
    (∫ w, f w ∂uniformLaw Ω) = ((Fintype.card Ω:ℝ)⁻¹) • ∑ w, f w := by
  simp [uniformLaw,integral_smul_measure]

end
end Cue.Routing
