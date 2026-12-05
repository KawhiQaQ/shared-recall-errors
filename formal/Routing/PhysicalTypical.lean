module
public import Routing.Typical
public import Routing.FiniteLocalization
@[expose] public section
namespace Cue.Routing
open Finset Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

theorem output_probability {n p} (E : Patterns n p → Prop) :
    (@prob n p fun w => E w.1)=(uniformLaw (Patterns n p)).real {x | E x} := by
  classical
  rw [finite_event]
  unfold prob
  have eq : ((Finset.univ : Finset (Disorder n p)).filter fun w => E w.1) =
      (Finset.univ.filter E).product (Finset.univ : Finset (Patterns n p)) := by ext; simp
  rw [eq]
  change (( ((Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Patterns n p))).card : ℕ) : ℝ) /
    (Fintype.card (Patterns n p × Patterns n p):ℝ) = _
  simp only [Finset.card_product,card_univ,Fintype.card_prod,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Patterns n p))]

theorem design_sparse (D : Designs) {α : ℝ} (ha : 0<α) :
    Tendsto (fun n => ((D.other α n+2:ℕ):ℝ)/n) atTop (𝓝 0) := by
  have h := ((D.load α ha).mul (D.sparse α ha)).add (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [(D.fanIn_infty α ha).eventually (eventually_gt_atTop (0:ℕ)),eventually_gt_atTop (0:ℕ)] with n hd hn
  change ((D.other α n:ℝ)+1)/(D.fanIn α n:ℝ)*((D.fanIn α n:ℝ)/n)+(n:ℝ)⁻¹ = _
  push_cast
  field_simp
  ring

theorem typical_global (D : Designs) {α η : ℝ} (ha : 0<α) (he : 0<η) :
    ∀ᶠ s in typical (D.other α), ‖bankMap s.2.1 Finset.univ‖^2 ≤ (1+η)*s.1 := by
  apply typical_iff.mpr
  have hh := global_spectral (.of_forall fun n => Nat.zero_lt_succ _) (design_sparse D ha) (show 1<1+η by linarith)
  apply hh.congr' (.of_forall fun n => ?_)
  simp only [not_le]
  exact (output_probability (fun X => (1+η)*n < ‖bankMap X Finset.univ‖^2)).symm

theorem typical_restricted (D : Designs) {α R : ℝ} (ha : 0<α) (hr : 0<R) (hu : R≤1) :
    ∀ᶠ s in typical (D.other α), ∀ F : Finset (Fin s.1), (F.card:ℝ) ≤ R*s.1 →
      ‖bankMap s.2.1 F‖^2 ≤ restrictedCoeff R*s.1 := by
  apply typical_iff.mpr
  have hh := restricted_spectral (.of_forall fun n => Nat.zero_lt_succ _) (design_sparse D ha) hr hu
  apply hh.congr' (.of_forall fun n => ?_)
  simp only [not_forall,not_le,exists_prop]
  exact (output_probability (fun X => ∃ F : Finset (Fin n), (F.card:ℝ) ≤ R*n ∧ restrictedCoeff R*n < ‖bankMap X F‖^2)).symm

theorem typical_residual (D : Designs) (f : Family) {α δ : ℝ} (ha : 0<α) (hδ : 0<δ) :
    ∀ᶠ s in typical (D.other α), ‖vec (residual (reference f s.2) s.2)‖^2 ≤ s.1*δ^2 := by
  let η := min 1 (δ^2/2)
  have hp : 0<η := lt_min zero_lt_one (by positivity)
  have h1 : η≤1 := min_le_left _ _
  have h2 : η≤δ^2/2 := min_le_right _ _
  have small : (1+η)*η ≤ δ^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
  filter_upwards [typical_global D ha hp,(typical_size (D.other α)).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn
  have h := reference_residual s.2 (referenceColumn (D.other α s.1) f) hn hs
  have eq : stored s.2 (referenceColumn (D.other α s.1) f) = reference f s.2 := by cases f <;> rfl
  rw [eq,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))

theorem separation (p : ℕ → ℕ) :
    Concentrates (p := p) (fun _ w => distanceRate (rival w) (target w)) (1/2) := by
  let V := fun n (x : Fin (p n+2) → Bool) => sign (x 0)*sign (x 1)
  have mean (n) : avg (V n)=0 := by
    have he : (0:Fin (p n+2)) ≠ 1 := by intro h; have a := congrArg Fin.val h; simp at a
    simpa [V,sign_mean] using avg_two_coordinates he sign sign
  have var (n) : avg (fun X : Patterns n (p n) => (∑ i,V n (X i))^2) = n := by
    rw [coordinate_variance Finset.univ (fun _ => V n) (fun i _ => mean n)]
    have sqr (x) : (V n x)^2=1 := by cases a : x 0 <;> cases b : x 1 <;> norm_num [V,a,b,sign]
    simp [sqr,avg_const]
  have eq (n) (hn : 0<n) (w : Disorder n (p n)) :
      distanceRate (rival w) (target w)-1/2 = -(∑ i,V n (w.1 i))/(2*n) := by
    have e (i : Fin n) : (if target w i ≠ rival w i then (1:ℝ) else 0) = (1-V n (w.1 i))/2 := by
      cases a : w.1 i 0 <;> cases b : w.1 i 1 <;> norm_num [target,rival,V,a,b,sign]
    unfold distanceRate defects
    rw [← sum_boole]
    simp_rw [e]
    rw [← sum_div,sum_sub_distrib]
    simp
    field_simp
    ring
  intro ε hε
  let Z := fun n (X : Patterns n (p n)) => (∑ i,V n (X i))^2
  have up : Tendsto (fun n : ℕ => (n:ℝ)/((2*n*ε)^2)) atTop (𝓝 0) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).div_const (4*ε^2)
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (n:ℝ)⁻¹/(4*ε^2) = _
    field_simp
    ring
  apply squeeze_zero' (.of_forall fun n => prob_nonneg' _) _ up
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  calc
   _ ≤ @prob n (p n) (fun w => (2*(n:ℝ)*ε)^2 ≤ Z n w.1) := by
    apply prob_mono
    intro w hw
    change ε < |distanceRate (rival w) (target w)-1/2| at hw
    rw [eq n hn,abs_div,abs_neg,abs_of_pos (show 0<2*(n:ℝ) by positivity),lt_div_iff₀ (by positivity)] at hw
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity)]
    nlinarith
   _ ≤ _ := by
    rw [output_probability (fun X => (2*(n:ℝ)*ε)^2 ≤ Z n X)]
    simpa only [Z,var] using avg_markov (fun X : Patterns n (p n) => sq_nonneg (∑ i,V n (X i))) (sq_pos_of_pos (show 0<2*(n:ℝ)*ε by positivity))
end
end Cue.Routing
