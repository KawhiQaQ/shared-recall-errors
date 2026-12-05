module
public import Routing.EmpiricalTransfer
public import Routing.LimitLaw
@[expose] public section
namespace Cue.Routing
open Finset Set Real Filter MeasureTheory
open scoped Topology
noncomputable section

theorem integral_complex_uniform {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : Ω → ℂ) :
    (∫ w, f w ∂uniformLaw Ω) = complexAvg f := by
  rw [uniform_integral,Complex.real_smul]
  simp [complexAvg,div_eq_inv_mul]

theorem complexAvg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℂ) :
    complexAvg (fun _ : Ω => c) = c := by simp [complexAvg,Fintype.card_ne_zero]

theorem complexAvg_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℂ) :
    complexAvg f = complexAvg (fun a => complexAvg (fun b => f (a,b))) := by
  unfold complexAvg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem complexAvg_separate {A B : Type*} [Fintype A] [Fintype B] (f : A → ℂ) (g : B → ℂ) :
    complexAvg (fun x : A×B => f x.1*g x.2) = complexAvg f*complexAvg g := by
  unfold complexAvg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_mul_sum]
  ring

theorem complexAvg_norm {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) : ‖complexAvg f‖ ≤ avg (fun w => ‖f w‖) := by
  unfold complexAvg avg
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem complexAvg_norm_diff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℂ) (c : ℂ) :
    ‖complexAvg f-c‖ ≤ avg (fun w => ‖f w-c‖) := by
  have he : complexAvg f-c = complexAvg (fun w => f w-c) := by
    unfold complexAvg
    rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul]
    field_simp [show (Fintype.card Ω:ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]
  rw [he]
  apply complexAvg_norm

/-- Draw two independent site indices in the *same* finite disorder sample. -/
def replicaLaw {E Ω I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I] (X : Ω → I → E) : ProbabilityMeasure (WithLp 2 (E×E)) :=
  ⟨(uniformLaw (Ω×(I×I))).map (fun w => WithLp.toLp 2 (X w.1 w.2.1,X w.1 w.2.2)),inferInstance⟩

def empiricalChar {E Ω I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (X : Ω → I → E) (w : Ω) (t : E) := complexAvg (fun i => phase (inner ℝ (X w i) t))

theorem replica_char {E Ω I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I] (X : Ω → I → E) (t : WithLp 2 (E×E)) :
    charFun (replicaLaw X) t = complexAvg (fun w => empiricalChar X w t.ofLp.1*empiricalChar X w t.ofLp.2) := by
  rw [charFun_apply]
  let F := fun (w : Ω×(I×I)) => WithLp.toLp 2 (X w.1 w.2.1,X w.1 w.2.2)
  change (∫ z, Complex.exp ((inner ℝ z t:ℂ)*Complex.I) ∂(uniformLaw _).map F) = _
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop),integral_complex_uniform,complexAvg_product]
  congr 1
  funext w
  change complexAvg (fun z : I×I => Complex.exp ((inner ℝ (F (w,z)) t:ℂ)*Complex.I)) = _
  have he (z : I×I) : Complex.exp ((inner ℝ (F (w,z)) t:ℂ)*Complex.I) =
      phase (inner ℝ (X w z.1) t.ofLp.1)*phase (inner ℝ (X w z.2) t.ofLp.2) := by
    rw [mul_comm,← phase,WithLp.prod_inner_apply]
    exact phase_add _ _
  simp_rw [he]
  exact complexAvg_separate (fun i : I => phase (inner ℝ (X w i) t.ofLp.1)) (fun i : I => phase (inner ℝ (X w i) t.ofLp.2))

/-- Lévy continuity for the two replicas converts an L¹ bound on empirical
characteristic functions into the correct joint weak limit, even with shared inputs. -/
theorem replica_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω I : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
    [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]
    (X : (n : ℕ) → Ω n → I n → E) (μ : ProbabilityMeasure E)
    (h : ∀ t : E, Tendsto (fun n => avg (fun w => ‖empiricalChar (X n) w t-charFun μ t‖)) atTop (𝓝 0)) :
    Tendsto (fun n => replicaLaw (X n)) atTop
      (𝓝 (⟨((μ : Measure E).prod μ).map (WithLp.toLp 2),inferInstance⟩ : ProbabilityMeasure (WithLp 2 (E×E)))) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [replica_char]
  change Tendsto _ _ (𝓝 (charFun (((μ:Measure E).prod μ).map (WithLp.toLp 2)) t))
  rw [charFun_prod]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have bound {n} (w : Ω n) (a : E) : ‖empiricalChar (X n) w a‖ ≤ 1 := by
    apply (complexAvg_norm _).trans
    simp [phase_norm,avg_const]
  have upper := (h t.ofLp.1).add (h t.ofLp.2)
  rw [zero_add] at upper
  apply squeeze_zero (fun _ => norm_nonneg _) _ upper
  intro n
  apply (complexAvg_norm_diff _ _).trans
  rw [← avg_add]
  apply avg_mono
  intro w
  let a := empiricalChar (X n) w t.ofLp.1
  let b := empiricalChar (X n) w t.ofLp.2
  let c := charFun μ t.ofLp.1
  let d := charFun μ t.ofLp.2
  change ‖a*b-c*d‖ ≤ ‖a-c‖+‖b-d‖
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (bound _ _))
    (mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one _))
end
end Cue.Routing
