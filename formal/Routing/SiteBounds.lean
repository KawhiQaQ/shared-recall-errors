module
public import Routing.Feedback
public import Routing.Transfer
@[expose] public section
open Finset Real
namespace Cue.Routing
noncomputable section
variable {n p : ℕ}

theorem support_norm (s z : Spins n) :
    ‖vec (supportedFlip z s)‖^2 = ((defects z s).card:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin n) : ((vec (supportedFlip z s)) i)^2 = if s i ≠ z i then (1:ℝ) else 0 := by
    by_cases hi : s i=z i <;> simp [supportedFlip,hi,pow_two,values,sign_sq]
  simp only [h,sum_boole,defects]

theorem support_vanish (s z : Spins n) (j : Fin n) (hj : j ∉ defects z s) : supportedFlip z s j = 0 := by
  simp [defects] at hj
  simp [supportedFlip,hj]

private theorem gauge_iff (s z : Spins n) (i : Fin n) :
    values z i*values s i = -1 ↔ s i ≠ z i := by
  cases hs : s i <;> cases hz : z i <;> norm_num [values,sign,hs,hz]

theorem finite_site_cover (w : Disorder n p) (S : Mask n) (g : ℝ) (z s : Spins n)
    (hs : Stable w S g s) {t : ℝ} (ht : 0 < t) :
    t^2 * symCount (defects z s) (predicted z w S g) ≤
      t^2*((univ.filter (fun i => |margin z w S g i| ≤ t)).card:ℝ) +
      2*‖vec (residual z w)‖^2 + 8*‖vec (Cue.applyK (feedback w) (supportedFlip z s))‖^2 := by
  classical
  let M := margin z w S g
  let V := residual z w
  let J := Cue.applyK (feedback w) (supportedFlip z s)
  let σ := fun i => values z i*values s i
  have hb (i : Fin n) : σ i=1 ∨ σ i= -1 := by
    cases hz : z i <;> cases hh : s i <;> norm_num [σ,values,sign,hz,hh]
  have h := Cue.mismatch_mass M (kick z s w) σ t ht hb (physical_stability w S g z s hs)
  have count (P : Fin n → Prop) [DecidablePred P] :
      (∑ i, if P i then t^2 else 0) = t^2*((univ.filter P).card:ℝ) := by
    rw [← sum_filter]
    simp [mul_comm]
  rw [count,count] at h
  have eqf : ((defects z s \ predicted z w S g) ∪ (predicted z w S g \ defects z s)) =
      univ.filter (fun i => ¬(σ i = -1 ↔ M i < 0)) := by
    ext i
    simp only [mem_union,mem_sdiff,defects,predicted,mem_filter,mem_univ,true_and,σ,M,margin,values]
    have hg : sign (z i)*sign (s i) = -1 ↔ s i ≠ z i := gauge_iff s z i
    tauto
  unfold symCount
  rw [eqf]
  apply h.trans
  have hkick : ∑ i,(kick z s w i)^2 ≤ 2*‖vec V‖^2+8*‖vec J‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    change (values z i*(V i-2*J i))^2 ≤ 2*(V i)^2+8*(J i)^2
    rw [mul_pow,show values z i^2=1 by rw [pow_two]; exact sign_sq _,one_mul]
    nlinarith [sq_nonneg (V i+2*J i)]
  linarith

/-- Physical energy identity for an arbitrary binary reference and endpoint. -/
theorem energy_defects (w : Disorder n p) (S : Mask n) (g : ℝ) (s z : Spins n) :
    (H w S g s-H w S g z)/2 =
      (∑ i ∈ defects z s, margin z w S g i) + Cue.pair (supportedFlip z s) (residual z w)
        - Cue.pair (supportedFlip z s) (Cue.applyK (feedback w) (supportedFlip z s)) := by
  have h := Cue.flip_energy _ (feedback_symm w) (fun i => g*field w S i) (values z) (supportedFlip z s)
  rw [← state_decomposition] at h
  unfold H
  rw [h]
  have hc : Cue.pair (supportedFlip z s) (Cue.applyK (feedback w) (values z)) +
      Cue.pair (supportedFlip z s) (fun i => g*field w S i) =
      (∑ i ∈ defects z s, margin z w S g i) + Cue.pair (supportedFlip z s) (residual z w) := by
    unfold Cue.pair defects
    rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases he : s i=z i
    · simp [supportedFlip,he]
    · simp only [supportedFlip,Ne,he,ite_false,not_false_eq_true,ite_true,margin,residual]
      have hh : values z i*values z i = 1 := sign_sq _
      nlinarith
  linarith

/-- Local-stability inequality summed on the actual competing spins. -/
theorem stable_defect_sum (w : Disorder n p) (S : Mask n) (g : ℝ) (s z : Spins n) (hs : Stable w S g s) :
    (∑ i ∈ defects z s, margin z w S g i) + Cue.pair (supportedFlip z s) (residual z w) ≤
    2*Cue.pair (supportedFlip z s) (Cue.applyK (feedback w) (supportedFlip z s)) := by
  unfold defects Cue.pair
  rw [sum_filter,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hh : s i=z i
  · simp [hh,supportedFlip]
  · have h := physical_stability w S g z s hs i
    rw [(gauge_iff s z i).mpr hh,neg_one_mul] at h
    simp only [kick] at h
    simp only [supportedFlip,Ne,hh,ite_false,not_false_eq_true,ite_true]
    change margin z w S g i+values z i*residual z w i ≤
      2*(values z i*Cue.applyK (feedback w) (supportedFlip z s) i)
    linarith
end
end Cue.Routing
