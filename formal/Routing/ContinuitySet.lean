module
public import Routing.Replica
@[expose] public section
namespace Cue.Routing
open Finset Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace I] [MeasurableSingletonClass I]

def siteFraction (X : Ω → I → E) (A : Set E) (w : Ω) := avg (fun i => A.indicator (fun _ => (1:ℝ)) (X w i))
def rect (A B : Set E) : Set (WithLp 2 (E×E)) := WithLp.ofLp ⁻¹' (A ×ˢ B)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem replica_rectangle (X : Ω → I → E) (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (replicaLaw X : Measure _).real (rect A B) = avg (fun w => siteFraction X A w*siteFraction X B w) := by
  classical
  have hrect : MeasurableSet (rect A B) := (hA.prod hB).preimage (by fun_prop)
  rw [← integral_indicator_one hrect]
  let F := fun (w : Ω×(I×I)) => WithLp.toLp 2 (X w.1 w.2.1,X w.1 w.2.2)
  change (∫ z, (rect A B).indicator (fun _ => (1:ℝ)) z ∂(uniformLaw _).map F) = _
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_const.indicator hrect).aestronglyMeasurable,← avg_eq_integral]
  have he (w : Ω×(I×I)) : (rect A B).indicator (fun _ => (1:ℝ)) (F w) =
        A.indicator (fun _ => (1:ℝ)) (X w.1 w.2.1)*B.indicator (fun _ => (1:ℝ)) (X w.1 w.2.2) := by
    by_cases a : X w.1 w.2.1 ∈ A <;> by_cases b : X w.1 w.2.2 ∈ B <;> simp [rect,F,Set.indicator,a,b]
  simp_rw [he]
  have split (f : Ω×(I×I) → ℝ) :
      avg f = avg (fun j => avg (fun k => f (j,k))) := by
    unfold avg
    rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
    ring
  rw [split]
  congr 1
  funext w
  unfold avg siteFraction avg
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum,Fintype.card_prod,Nat.cast_mul]
  ring

omit [InnerProductSpace ℝ E] [BorelSpace E] in
theorem limiting_rectangle (μ : ProbabilityMeasure E) (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (((μ : Measure E).prod μ).map (WithLp.toLp 2)).real (rect A B) =
      (μ : Measure E).real A*(μ : Measure E).real B := by
  have hm : MeasurableSet (rect A B) := (hA.prod hB).preimage (by fun_prop)
  unfold Measure.real
  rw [Measure.map_apply (by fun_prop) hm]
  change (((μ:Measure E).prod μ) (A ×ˢ B)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul]

omit [InnerProductSpace ℝ E] in
theorem rectangle_boundary (μ : ProbabilityMeasure E) (A B : Set E)
    (hA : (μ:Measure E) (frontier A)=0) (hB : (μ:Measure E) (frontier B)=0) :
    ((μ : Measure E).prod μ).map (WithLp.toLp 2) (frontier (rect A B))=0 := by
  have h := (WithLp.prod_continuous_ofLp 2 E E).frontier_preimage_subset (A ×ˢ B)
  apply measure_mono_null h
  rw [Measure.map_apply (by fun_prop) ((isClosed_frontier).measurableSet.preimage (by fun_prop))]
  change ((μ:Measure E).prod μ) (frontier (A ×ˢ B)) = 0
  rw [frontier_prod_eq,measure_union_null_iff]
  simp [Measure.prod_prod,hA,hB]

/-- A two-replica weak limit gives concentration of the empirical mass
on every continuity set, including the degenerate identical-layout Gaussian. -/
theorem site_fraction_concentrates {Ω I : ℕ → Type*} [∀ n,Fintype (Ω n)] [∀ n,Nonempty (Ω n)]
    [∀ n,Fintype (I n)] [∀ n,Nonempty (I n)] [∀ n,MeasurableSpace (Ω n)] [∀ n,MeasurableSingletonClass (Ω n)]
    [∀ n,MeasurableSpace (I n)] [∀ n,MeasurableSingletonClass (I n)]
    (X : (n : ℕ) → Ω n → I n → E) (μ : ProbabilityMeasure E)
    (h : Tendsto (fun n => replicaLaw (X n)) atTop
      (𝓝 (⟨((μ:Measure E).prod μ).map (WithLp.toLp 2),inferInstance⟩ : ProbabilityMeasure (WithLp 2 (E×E)))))
    {A : Set E} (hm : MeasurableSet A) (hbd : (μ:Measure E) (frontier A)=0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (uniformLaw (Ω n)).real
      {w | ε < |siteFraction (X n) A w-(μ:Measure E).real A|}) atTop (𝓝 0) := by
  classical
  let q := (μ:Measure E).real A
  let Z := fun n => siteFraction (X n) A
  have moment (B : Set E) (hmB : MeasurableSet B) (hbB : (μ:Measure E) (frontier B)=0) :
      Tendsto (fun n => avg (fun w => Z n w*siteFraction (X n) B w)) atTop (𝓝 (q*(μ:Measure E).real B)) := by
    have hb := rectangle_boundary μ A B hbd hbB
    have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := rect A B) hb
    have hh' := (ENNReal.tendsto_toReal (measure_ne_top (((μ:Measure E).prod μ).map (WithLp.toLp 2)) (rect A B))).comp hh
    change Tendsto (fun n => (replicaLaw (X n):Measure _).real (rect A B)) atTop (𝓝 ((((μ:Measure E).prod μ).map (WithLp.toLp 2)).real (rect A B))) at hh'
    simpa only [replica_rectangle _ _ _ hm hmB,limiting_rectangle _ _ _ hm hmB,Z,q] using hh'
  have hmean : Tendsto (fun n => avg (Z n)) atTop (𝓝 q) := by
    simpa [siteFraction,avg_const] using moment Set.univ MeasurableSet.univ (by simp)
  have hsq := moment A hm hbd
  have hvar : Tendsto (fun n => avg (fun w => (Z n w-q)^2)) atTop (𝓝 0) := by
    have he (n) : avg (fun w => (Z n w-q)^2) = avg (fun w => Z n w*Z n w)-(2*q)*avg (Z n)+q^2 := by
      have hx (w : Ω n) : (Z n w-q)^2 = (Z n w*Z n w-(2*q)*Z n w)+q^2 := by ring
      simp_rw [hx]
      rw [avg_add,avg_sub,avg_mul,avg_const]
    simp_rw [he]
    convert (hsq.sub (hmean.const_mul (2*q))).add_const (q^2) using 1
    dsimp only [q]
    ring_nf
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (show Tendsto (fun n => avg (fun w => (Z n w-q)^2)/ε^2) atTop (𝓝 0) by simpa using hvar.div_const (ε^2))
  intro n
  apply (measureReal_mono _).trans (avg_markov (fun w : Ω n => sq_nonneg (Z n w-q)) (sq_pos_of_pos hε))
  intro w hw
  have hh : ε < |Z n w-q| := hw
  change ε^2 ≤ (Z n w-q)^2
  exact sq_le_sq.mpr (by simpa [abs_of_pos hε] using hh.le)
end
end Cue.Routing
