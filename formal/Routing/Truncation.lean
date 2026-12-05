module
public import Routing.LinearTests
public import Routing.LowerBracket
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set ProbabilityTheory MeasureTheory
open scoped Topology
noncomputable section

theorem gaussian_first_tail {b : ℝ} (hb : 0 ≤ b) :
    (∫ z, (Ioi b).indicator id z ∂normal)=density b := by
  have d (x) (_ : x∈Ici b) : HasDerivAt (fun y => -density y) (x*density x) x := by
    simpa only [Pi.neg_def,neg_mul,neg_neg] using (density_derivative x).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' d (fun x hx => mul_nonneg (hb.trans hx.le) (density_strict_pos _).le) density_zero_atTop.neg
  rw [show (∫ z, (Ioi b).indicator id z ∂normal) = ∫ z, density z*((Ioi b).indicator id z) by
    simpa only [smul_eq_mul] using (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := (Ioi b).indicator id) one_ne_zero)]
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Ioi]
  simpa [mul_comm] using h

theorem gaussian_hinge {σ m a : ℝ} (hσ : 0 < σ) (hm : a ≤ m) :
    (∫ x, max 0 (a-(m-σ*x)) ∂normal)  ≤  σ*density ((m-a)/σ) := by
  let b := (m-a)/σ
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hm) hσ.le
  have hi : Integrable (fun x : ℝ => x) normal := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have lo : Integrable (fun x : ℝ => max 0 (a-(m-σ*x))) normal :=
    (integrable_const (0:ℝ)).sup ((integrable_const a).sub ((integrable_const m).sub (hi.const_mul _)))
  have up : Integrable (fun x => σ*((Ioi b).indicator id x)) normal := (hi.indicator measurableSet_Ioi).const_mul _
  have pt (x : ℝ) : max 0 (a-(m-σ*x))  ≤  σ*((Ioi b).indicator id x) := by
    by_cases h : b < x
    · rw [Set.indicator_of_mem h,id_eq]
      exact max_le (mul_nonneg hσ.le (hb.trans h.le)) (by linarith)
    · rw [Set.indicator_of_notMem h,mul_zero]
      have ht := (le_div_iff₀ hσ).mp (le_of_not_gt h)
      exact max_le le_rfl (by linarith)
  have h := integral_mono lo up pt
  rwa [integral_const_mul,gaussian_first_tail hb] at h

def hinge (g a : ℝ) (z : FieldPair) := max 0 (a-(1+g*z.ofLp.1))

theorem hinge_growth (g a : ℝ) : LinearGrowth (hinge g a) (|a-1|+|g|) := by
  intro z
  unfold hinge
  rw [abs_of_nonneg (le_max_left ..)]
  apply max_le (by positivity)
  have h : a-(1+g*z.ofLp.1)  ≤  |a-1| + |g| * |z.ofLp.1| := by
    rw [← abs_mul]; linarith [le_abs_self (a-1),neg_abs_le (g*z.ofLp.1)]
  apply h.trans
  nlinarith only [mul_nonneg (abs_nonneg (a-1)) (abs_nonneg z.ofLp.1),mul_nonneg (abs_nonneg (a-1)) (abs_nonneg z.ofLp.2),
    mul_nonneg (abs_nonneg g) (abs_nonneg z.ofLp.2),abs_nonneg g]

theorem branch_hinge (f : Family) {g α δ a : ℝ} (hg : 0 < g) (ha : 0 < α) (hδ : δ∈Icc (0:ℝ) 1)
    (hcut : a ≤ leastMargin f g) :
    (∫ z, hinge g a z ∂(branchLaw f α δ))  ≤  g*√α*density ((leastMargin f g-a)/(g*√α)) := by
  let σ := g*√α
  have hp : 0 < σ := by dsimp [σ]; positivity
  let P := fun m => pairLaw m (commonAmplitude α δ) (privateAmplitude α δ)
  let h := fun z : ℝ => max 0 (a-(1+g*z))
  have hc : Continuous h := by dsimp [h]; fun_prop
  have integral (m : ℝ) : (∫ z, hinge g a z ∂P m) = ∫ x, max 0 (a-((1+g*m)-σ*x)) ∂normal := by
    have map := coordinate_law m ha.le hδ false
    have hmap := congrArg (fun μ : Measure ℝ => ∫ x, h x ∂μ) map
    rw [integral_map (coord_cont false).measurable.aemeasurable hc.aestronglyMeasurable,integral_map (by fun_prop) hc.aestronglyMeasurable] at hmap
    apply hmap.trans
    apply integral_congr_ae (.of_forall fun x => ?_)
    dsimp [h,σ]; ring_nf
  have bound (m) (lo : leastMargin f g ≤ 1+g*m) :
      (∫ z, hinge g a z ∂P m)  ≤  σ*density ((leastMargin f g-a)/σ) := by
    rw [integral]
    exact (gaussian_hinge hp (hcut.trans lo)).trans (mul_le_mul_of_nonneg_left (density_anti
      (div_nonneg (sub_nonneg.mpr hcut) hp.le) (div_le_div_of_nonneg_right (by linarith) hp.le)) hp.le)
  cases f with
  | ground | allStable => exact bound 1 (by simp [leastMargin])
  | fromRival =>
    change (∫ z, hinge g a z ∂(2:ENNReal)⁻¹ • ((P 1:Measure FieldPair)+(P (-1):Measure FieldPair)))  ≤  _
    have hi (m : ℝ) : Integrable (hinge g a) (P m) := by
      have coord := coordinate_law m ha.le hδ false
      have hi : Integrable (fun x : ℝ => x) normal := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
      have aff := (integrable_const m).sub (hi.const_mul (√α))
      have z : Integrable id ((P m:Measure _).map (coordinate false)) := by
        rw [coord]; exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr aff
      have z' := (integrable_map_measure (by fun_prop : AEStronglyMeasurable id ((P m:Measure _).map (coordinate false))) (coord_cont false).measurable.aemeasurable).mp z
      exact (integrable_const (0:ℝ)).sup ((integrable_const a).sub ((integrable_const 1).add (z'.const_mul g)))
    rw [integral_smul_measure,integral_add_measure (hi _) (hi _)]
    simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
    have low := bound (-1) (by simp [leastMargin] <;> linarith)
    have high := bound 1 (by simp [leastMargin] <;> linarith)
    change _ ≤ σ*density ((leastMargin .fromRival g-a)/σ)
    linarith

theorem truncation_mean (D : Designs) (f : Family) {g α a : ℝ} (hg : 0 < g) (ha : 0 < α) (hcut : a ≤ leastMargin f g) :
    ∃ T : ℝ, Concentrates (p := D.other α) (fun n w => avg (fun i => max 0 (a-margin (reference f w) w (D.first α n) g i))) T ∧
      T  ≤  g*√α*density ((leastMargin f g-a)/(g*√α)) := by
  let D' : Designs := {D with second := D.first, degrees := fun α n i => ⟨(D.degrees α n i).1,(D.degrees α n i).1⟩}
  let C : CommonChange D' := {
    k := fun _ _ => 0
    delta := fun _ => 0
    uniform := by simp [replacement,D']
    inside := by intro α _; simpa using (tendsto_const_nhds (f := atTop (α := ℕ)) (x := (0:ℝ))) }
  have h := linear_test D' C f ha (hinge g a) (by unfold hinge; fun_prop) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hinge_growth g a)
  refine ⟨_,?_,branch_hinge f hg ha ⟨le_rfl,zero_le_one⟩ hcut⟩
  convert h using 1
  funext n w
  unfold fieldTest
  congr 1
  funext i
  simp [hinge,sitePair,margin,values,D',mul_assoc]
end
end Cue.Routing
