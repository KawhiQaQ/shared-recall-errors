module
public import Routing.PhysicalTypical
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

theorem exp_neg_quadratic {u : ℝ} (hu : 0≤u) : exp (-u) ≤ 1-u+u^2 := by
  rw [exp_neg]
  have h := add_one_le_exp u
  calc
    _ ≤ (u+1)⁻¹ := inv_anti₀ (by positivity) h
    _ ≤ _ := by
      rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg hu 3]

theorem lower_grid_tail {n P K : ℕ} {η : ℝ} (he : 0<η) :
    (uniformLaw (Fin n → Fin P → Bool)).real {X | ∃ g : Grid P K,
      let v := gridVector g
      let μ := ∑ i, (v i)^2
      μ ≤ 1 ∧ rowPower Finset.univ X v ≤ n*(μ-η)} ≤
      exp (((K+2)*P:ℕ)*log 2+n*(-η^2/12)) := by
  classical
  let E := fun (g : Grid P K) (X : Fin n → Fin P → Bool) =>
    (∑ i, (gridVector g i)^2)≤1 ∧ rowPower Finset.univ X (gridVector g)≤n*((∑ i, (gridVector g i)^2)-η)
  let s := η/6
  have hs : 0<s := by dsimp [s]; positivity
  have point (g : Grid P K) : (uniformLaw _).real {X | E g X} ≤ exp (n*(-η^2/12)) := by
    let v := gridVector g
    let μ := ∑ i, (v i)^2
    by_cases unit : μ≤1
    · let W := fun w => (linearSign v w)^2
      have mv := projection_column_moments v
      have mw : avg W=μ := mv.1
      have mu0 : 0≤μ := sum_nonneg fun _ _ => sq_nonneg _
      have moment : avg (fun w => exp (-(s*W w))) ≤ exp (-s*μ+3*s^2) := by
        have h := avg_mono (fun w => exp_neg_quadratic (mul_nonneg hs.le (sq_nonneg (linearSign v w))))
        apply h.trans
        simp only [mul_pow,← pow_mul,avg_add,avg_sub,avg_const,avg_mul,mv.1]
        have small : μ^2≤1 := by nlinarith [mul_nonneg mu0 (sub_nonneg.mpr unit)]
        apply le_trans _ (Real.add_one_le_exp _)
        change _ ≤ (-s*μ+3*s^2)+1
        nlinarith only [mul_le_mul_of_nonneg_left mv.2 (sq_nonneg s),mul_le_mul_of_nonneg_left small (sq_nonneg s)]
      let F := fun X : Fin n → Fin P → Bool => exp (-s*rowPower Finset.univ X v)
      have factor (X) : F X=∏ j, exp (-(s*W (X j))) := by simp only [F,rowPower,W,mul_sum,exp_sum,neg_mul]
      have inte : avg F ≤ exp (n*(-s*μ+3*s^2)) := by
        change avg (fun X => F X)≤_
        simp_rw [factor]
        unfold avg
        rw [cube_product (fun (_ : Fin n) (w : Fin P → Bool) => exp (-(s*W w))),prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
        exact pow_le_pow_left₀ (avg_nonneg fun w => (exp_pos _).le) moment _
      let t := exp (-s*(n*(μ-η)))
      apply (measureReal_mono (s₂ := {X | t ≤ F X}) _).trans ((avg_markov (fun X => (exp_pos _).le : ∀ X, 0 ≤ F X) (exp_pos _ : 0<t)).trans _)
      · intro X h
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2 (neg_nonpos.mpr hs.le))
      · apply (div_le_div_of_nonneg_right inte (exp_pos _).le).trans_eq
        dsimp [t,s]
        rw [← exp_sub]
        congr 1
        ring
    · have eq : {X | E g X}=∅ := by ext X; exact iff_false_intro (fun h => unit h.1)
      rw [eq,measureReal_empty]; exact (exp_pos _).le
  change (uniformLaw _).real {X | ∃ g, E g X} ≤ _
  rw [show {X | ∃ g, E g X}= ⋃ g ∈ (univ : Finset (Grid P K)), {X | E g X} by ext; simp]
  apply (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum (fun g _ => point g)).trans _)
  rw [sum_const,nsmul_eq_mul,card_univ,exp_add,Real.exp_nat_mul (log 2),Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact_mod_cast grid_card P K

theorem typical_lower_grid (D : Designs) {α η : ℝ} (ha : 0<α) (he : 0<η) (K : ℕ) :
    ∀ᶠ s in typical (D.other α), ∀ g : Grid (D.other α s.1+2) K,
      (∑ i, (gridVector g i)^2)≤1 →
      s.1*((∑ i, (gridVector g i)^2)-η) ≤ rowPower Finset.univ s.2.1 (gridVector g) := by
  apply typical_iff.mpr
  apply squeeze_zero (fun _ => prob_nonneg' _) _ (dimension_tail (design_sparse D ha) (K+2) (show -η^2/12<0 by nlinarith [sq_pos_of_pos he]))
  intro n
  let bad := fun X : Patterns n (D.other α n) => ∃ g : Grid _ K,
      (∑ i, (gridVector g i)^2)≤1 ∧ rowPower Finset.univ X (gridVector g) ≤ n*((∑ i, (gridVector g i)^2)-η)
  apply (le_trans (b := @prob n (D.other α n) (fun w => bad w.1)) _ _)
  · apply prob_mono
    intro w h
    push_neg at h
    obtain ⟨g,hu,hv⟩ := h
    exact ⟨g,hu,hv.le⟩
  · rw [output_probability bad]
    exact lower_grid_tail he
end
end Cue.Routing
