module
public import Routing.BranchLaw
public import Routing.ContinuitySet
@[expose] public section
open Filter Set MeasureTheory Finset Real
open scoped Topology
namespace Cue.Routing
noncomputable section

def fieldFraction {n p} (f : Family) (w : Disorder n p) (S T : Mask n)
    (C : Finset (Fin n)) (A : Set FieldPair) : ℝ := by
  classical
  exact ((C.filter fun i => WithLp.toLp 2 (sitePair f w S T i) ∈ A).card:ℝ)/(C.card:ℝ)

/-- Empirical convergence on every Gaussian continuity set, for any fixed
class of growing size. Includes completely shared menus and singular pair laws. -/
theorem reference_lln (f : Family) (p d : ℕ → ℕ) (S T : (n : ℕ) → Mask n) (C : (n : ℕ) → Finset (Fin n))
    (hS : ∀ n i, ((S n) i).card = d n) (hT : ∀ n i, ((T n) i).card = d n)
    (o : ℕ → ℕ) (hover : ∀ n, ∀ i ∈ C n, (S n i ∩ T n i).card=o n) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop) (hα : Tendsto (fun n => ((p n+1:ℕ):ℝ)/d n) atTop (𝓝 α))
    (ho : Tendsto (fun n => (o n:ℝ)/d n) atTop (𝓝 (1-δ))) (hC : Tendsto (fun n => ((C n).card:ℝ)) atTop atTop)
    {A : Set FieldPair} (hm : MeasurableSet A) (hbd : (branchLaw f α δ : Measure _) (frontier A)=0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => @prob n (p n) fun w =>
      ε < |fieldFraction f w (S n) (T n) (C n) A-(branchLaw f α δ:Measure _).real A|) atTop (𝓝 0) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hC.eventually (eventually_gt_atTop (0:ℝ)))
  let k := fun j => j+N
  let Ix := fun j => ↥(C (k j))
  let Ω := fun j => Disorder (k j) (p (k j))
  have hne (j : ℕ) : (C (k j)).Nonempty := card_pos.mp (by exact_mod_cast hN (k j) (by dsimp [k]; omega))
  let (j : ℕ) : Nonempty (Ix j) := (hne j).to_subtype
  let X := fun (j : ℕ) (w : Ω j) (i : Ix j) => WithLp.toLp 2 (sitePair f w (S (k j)) (T (k j)) i.val)
  let μ := branchLaw f α δ
  have cf (j : ℕ) (w : Ω j) (t : FieldPair) : empiricalChar (X j) w t =
      empiricalPhase f w (S (k j)) (T (k j)) (C (k j)) t.ofLp.1 t.ofLp.2 := by
    unfold empiricalChar complexAvg empiricalPhase
    rw [Fintype.card_coe]
    congr 1
    convert Finset.sum_coe_sort (C (k j)) (fun i => phase (t.ofLp.1*(sitePair f w (S (k j)) (T (k j)) i).1+
      t.ofLp.2*(sitePair f w (S (k j)) (T (k j)) i).2)) using 1
    apply sum_congr rfl
    intro i _
    congr 1
  have hc (t : FieldPair) : Tendsto (fun j => avg (fun w => ‖empiricalChar (X j) w t-charFun μ t‖)) atTop (𝓝 0) := by
    simp_rw [cf]
    dsimp only [μ]
    rw [branch_char f hα0 hδ]
    exact (array_field_char f p d S T C hS hT o hover hd hα ho hC t.ofLp.1 t.ofLp.2).comp (tendsto_add_atTop_nat N)
  have hl := site_fraction_concentrates X μ (replica_limit X μ hc) hm hbd hε
  have frac (j : ℕ) (w : Ω j) : siteFraction (X j) A w =
      fieldFraction f w (S (k j)) (T (k j)) (C (k j)) A := by
    unfold siteFraction avg fieldFraction
    rw [Fintype.card_coe]
    congr 1
    change (∑ i : ↥(C (k j)), A.indicator (fun _ => (1:ℝ)) (WithLp.toLp 2 (sitePair f w (S (k j)) (T (k j)) i.val))) = _
    rw [Finset.sum_coe_sort (C (k j)) (fun i => A.indicator (fun _ => (1:ℝ)) (WithLp.toLp 2 (sitePair f w (S (k j)) (T (k j)) i)))]
    simp only [Set.indicator,sum_boole]
  apply (tendsto_add_atTop_iff_nat N).mp
  refine hl.congr' (.of_forall fun j => ?_)
  simp_rw [frac]
  exact disorder_probability _
end
end Cue.Routing
