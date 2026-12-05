module
public import Routing.PhysicalTypical
@[expose] public section
namespace Cue.Routing
open Finset Filter Set Real MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace I] [MeasurableSingletonClass I]

def testProduct (f : E →ᵇ ℝ) : WithLp 2 (E×E) →ᵇ ℝ :=
  f.compContinuous ⟨fun z => z.ofLp.1,by fun_prop⟩ * f.compContinuous ⟨fun z => z.ofLp.2,by fun_prop⟩

theorem replica_test (X : Ω → I → E) (f : E →ᵇ ℝ) :
    (∫ z, testProduct f z ∂(replicaLaw X)) = avg (fun w => (avg (fun i => f (X w i)))^2) := by
  let F := fun w : Ω×(I×I) => WithLp.toLp 2 (X w.1 w.2.1,X w.1 w.2.2)
  change (∫ z, testProduct f z ∂(uniformLaw _).map F) = _
  rw [integral_map (measurable_of_finite _).aemeasurable (testProduct f).continuous.aestronglyMeasurable,← avg_eq_integral]
  change avg (fun w : Ω×(I×I) => f (X w.1 w.2.1)*f (X w.1 w.2.2))=_
  rw [avg_product,avg_exchange]
  congr 1
  funext w
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  dsimp only
  rw [← sum_mul_sum]
  ring

theorem limit_test (μ : ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    (∫ z, testProduct f z ∂((μ:Measure E).prod μ).map (WithLp.toLp 2)) = (∫ x, f x ∂μ)^2 := by
  rw [integral_map (by fun_prop) (testProduct f).continuous.aestronglyMeasurable]
  change (∫ z : E×E, f z.1*f z.2 ∂(μ:Measure E).prod μ)=_
  rw [integral_prod_mul,sq]

theorem replica_test_limit {Ω I : ℕ → Type*} [∀ n,Fintype (Ω n)] [∀ n,Nonempty (Ω n)]
    [∀ n,Fintype (I n)] [∀ n,Nonempty (I n)] [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSingletonClass (Ω n)]
    [∀ n,MeasurableSpace (I n)] [∀ n,MeasurableSingletonClass (I n)]
    (X : (n : ℕ) → Ω n → I n → E) (μ : ProbabilityMeasure E) (f : E →ᵇ ℝ)
    (h : Tendsto (fun n => replicaLaw (X n)) atTop
      (𝓝 (⟨((μ:Measure E).prod μ).map (WithLp.toLp 2),inferInstance⟩ : ProbabilityMeasure (WithLp 2 (E×E)))))
    {ε : ℝ} (he : 0<ε) : Tendsto (fun n => (uniformLaw (Ω n)).real
      {w | ε < |avg (fun i => f (X n w i)) - ∫ x, f x ∂μ|}) atTop (𝓝 0) := by
  let m := ∫ x, f x ∂μ
  let u := f-BoundedContinuousFunction.const E m
  have hz : (∫ x, u x ∂μ)=0 := by
    change (∫ x, (f x-m) ∂μ)=0
    rw [integral_sub (μ := (μ : Measure E)) (f.integrable (μ := (μ : Measure E))) (integrable_const (μ := (μ : Measure E)) m),integral_const]; simp [m]
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (testProduct u)
  change Tendsto (fun n => ∫ z, testProduct u z ∂(replicaLaw (X n))) atTop (𝓝 (∫ z, testProduct u z ∂((μ:Measure E).prod μ).map (WithLp.toLp 2))) at hh
  simp only [replica_test,limit_test,hz,zero_pow (by decide : 2≠0)] at hh
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (show Tendsto (fun n => avg (fun w => (avg (fun i => u (X n w i)))^2)/ε^2) atTop (𝓝 0) by simpa using hh.div_const (ε^2))
  intro n
  apply (measureReal_mono _).trans (avg_markov (fun w => sq_nonneg (avg (fun i => u (X n w i)))) (sq_pos_of_pos he))
  intro w hw
  change ε^2≤(avg (fun i => f (X n w i)-m))^2
  rw [avg_sub,avg_const]
  exact sq_le_sq.mpr (by simpa only [abs_of_pos he] using hw.le)

def fieldTest {n p} (f : Family) (w : Disorder n p) (S T : Mask n) (v : FieldPair → ℝ) :=
  avg (fun i => v (WithLp.toLp 2 (sitePair f w S T i)))

theorem bounded_test (D : Designs) (C : CommonChange D) (f : Family) {α : ℝ} (ha : 0<α) (v : FieldPair →ᵇ ℝ) :
    Concentrates (p := D.other α) (fun n w => fieldTest f w (D.first α n) (D.second α n) v)
      (∫ x, v x ∂(branchLaw f α (C.delta α))) := by
  let P := D.other α
  let M := fun n => (Finset.univ : Finset (Fin n))
  have ns : Tendsto (fun n => ((M n).card:ℝ)) atTop atTop := by simpa [M] using (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨hδ,ho⟩ := design_overlap D ha M (C.k α) (fun n i _ => C.uniform α n i) ns (C.inside α ha)
  let o := fun n => D.fanIn α n-C.k α n
  have hov (n i) (_ : i∈M n) : (D.first α n i ∩ D.second α n i).card=o n := by
    have h := card_sdiff_add_card_inter (D.first α n i) (D.second α n i)
    have eq := C.uniform α n i
    unfold replacement at eq
    rw [eq,(D.degrees α n i).1] at h
    dsimp only [o]; omega
  let μ := branchLaw f α (C.delta α)
  let X := fun (n : ℕ) (w : Disorder (n+1) (P (n+1))) (i : Fin (n+1)) => WithLp.toLp 2 (sitePair f w (D.first α (n+1)) (D.second α (n+1)) i)
  have cf (n w) (t : FieldPair) : empiricalChar (X n) w t = empiricalPhase f w (D.first α (n+1)) (D.second α (n+1)) (M (n+1)) t.ofLp.1 t.ofLp.2 := by
    unfold empiricalChar complexAvg empiricalPhase
    simp only [Fintype.card_fin,M,card_univ]
    congr 1
  have char (t : FieldPair) : Tendsto (fun n => avg (fun w => ‖empiricalChar (X n) w t-charFun μ t‖)) atTop (𝓝 0) := by
    simp_rw [cf]
    dsimp only [μ]
    rw [branch_char f ha.le hδ]
    have ld : Tendsto (fun n => ((D.other α n+1:ℕ):ℝ)/D.fanIn α n) atTop (𝓝 α) := by simpa using D.load α ha
    exact (array_field_char f _ _ _ _ M (fun n i => (D.degrees α n i).1) (fun n i => (D.degrees α n i).2)
      o hov ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (D.fanIn_infty α ha)) ld ho ns t.ofLp.1 t.ofLp.2).comp (tendsto_add_atTop_nat 1)
  intro ε he
  have hh := replica_test_limit X μ v (replica_limit X μ char) he
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hh.congr' (.of_forall fun n => ?_)
  exact disorder_probability _
end
end Cue.Routing
