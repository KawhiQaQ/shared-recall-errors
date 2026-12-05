module
public import Routing.ArrayField
public import Routing.LimitLaw
@[expose] public section
namespace Cue.Routing
open Filter Set Real MeasureTheory
noncomputable section

def halfMixture {E : Type*} [MeasurableSpace E] (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(2:ENNReal)⁻¹ • ((μ:Measure E)+(ν:Measure E)),⟨by simp; exact ENNReal.inv_two_add_inv_two⟩⟩

theorem mixture_char {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : ProbabilityMeasure E) (t : E) :
    charFun (halfMixture μ ν) t = (charFun μ t+charFun ν t)/2 := by
  let f := fun x : E => Complex.exp ((inner ℝ x t:ℂ)*Complex.I)
  have hi (P : ProbabilityMeasure E) : Integrable f (P:Measure E) := by
    apply (integrable_const (μ := (P:Measure E)) (1:ℝ)).mono' (by dsimp [f]; fun_prop)
    apply Filter.Eventually.of_forall
    intro x
    exact (Complex.norm_exp_ofReal_mul_I _).le
  change (∫ x, f x ∂(2:ENNReal)⁻¹ • ((μ:Measure E)+(ν:Measure E))) = _
  rw [integral_smul_measure,integral_add_measure (hi μ) (hi ν)]
  change _ = ((∫ x, f x ∂(μ:Measure E))+(∫ x, f x ∂(ν:Measure E)))/2
  simp [Complex.real_smul,div_eq_inv_mul,mul_add]

def branchLaw (f : Family) (α δ : ℝ) : ProbabilityMeasure FieldPair :=
  let pos := pairLaw 1 (commonAmplitude α δ) (privateAmplitude α δ)
  match f with
  | .fromRival => halfMixture pos (pairLaw (-1) (commonAmplitude α δ) (privateAmplitude α δ))
  | _ => pos

theorem branch_char (f : Family) {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1) (t : FieldPair) :
    let x := t.ofLp.1
    let y := t.ofLp.2
    charFun (branchLaw f α δ) t = limitingPhase f (x+y) (α*(x^2+y^2+2*(1-δ)*x*y)) := by
  cases f with
  | ground | allStable => simpa [branchLaw,limitingPhase] using pairLaw_char_at_load 1 hα hδ t
  | fromRival =>
    simp only [branchLaw,mixture_char,pairLaw_char_at_load _ hα hδ,one_mul,neg_one_mul,limitingPhase]
    rw [← add_mul,Complex.ofReal_mul]
    have he (z : ℝ) : (phase z+phase (-z))/2 = (Real.cos z:ℂ) := by
      simp [phase,Complex.cos,mul_comm]
    rw [← he]
    ring

theorem marginal_char (m : ℝ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1) (t : ℝ) :
    charFun (pairLaw m (commonAmplitude α δ) (privateAmplitude α δ)) (WithLp.toLp 2 (t,(0:ℝ))) =
      phase (m*t)*(Real.exp (-(α*t^2)/2):ℝ) := by
  simpa using pairLaw_char_at_load m hα hδ (WithLp.toLp 2 (t,(0:ℝ)))
end
end Cue.Routing
