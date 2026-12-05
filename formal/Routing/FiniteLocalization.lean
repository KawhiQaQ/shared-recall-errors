module
public import Routing.Margins
public import Routing.CuePower
public import Routing.SiteBounds
@[expose] public section
namespace Cue.Routing
open Finset Real
noncomputable section
variable {n p : ℕ}

def distanceRate (z s : Spins n) : ℝ := ((defects z s).card:ℝ)/n

theorem lower_margin (f : Family) (w : Disorder n p) (S : Mask n) {g : ℝ} (hg : 0 ≤ g) (i : Fin n) :
    leastMargin f g - g*|cueNoise w S i| ≤ margin (reference f w) w S g i := by
  let a := cueNoise w S i
  have h : field w S i = sign (target w i)+a := by dsimp [a,cueNoise]; ring
  have hz := neg_abs_le a
  have hp := le_abs_self a
  change leastMargin f g-g*|a| ≤ _
  cases f <;> unfold margin <;> rw [h] <;> simp only [reference,leastMargin,values]
  all_goals cases ht : target w i <;> simp [sign,ht] at *
  all_goals first | nlinarith [mul_nonneg hg (show 0 ≤ |a|+a by linarith),mul_nonneg hg (sub_nonneg.mpr hp)]
                  | cases hr : rival w i <;> simp [sign,hr] <;>
                    nlinarith [mul_nonneg hg (show 0 ≤ |a|+a by linarith),mul_nonneg hg (sub_nonneg.mpr hp)]

theorem subset_abs (x : Fin n → ℝ) (B : Finset (Fin n)) (hn : 0 < n) :
    (∑ i ∈ B, |x i|)/(n:ℝ) ≤ √( ((B.card:ℝ)/n)*avg (fun i => (x i)^2)) := by
  apply le_sqrt_of_sq_le
  have hh := sum_mul_sq_le_sq_mul_sq B (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hh
  have hs := sum_le_univ_sum_of_nonneg (s := B) (fun j => sq_nonneg (x j))
  unfold avg
  rw [Fintype.card_fin,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))).mpr
  convert hh.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg B.card)) using 1
  field_simp

theorem truncated_margin (f : Family) (w : Disorder n p) (S : Mask n) {g a : ℝ} (hg : 0 ≤ g)
    (ha : a ≤ leastMargin f g) (F : Finset (Fin n)) (hn : 0<n) :
    a*((F.card:ℝ)/n)-g*√(marginFraction f w S g a * noisePower w S) ≤
    (∑ i ∈ F, margin (reference f w) w S g i)/(n:ℝ) := by
  let M := margin (reference f w) w S g
  let B := univ.filter fun i => M i<a
  let x := fun i => |cueNoise w S i|
  have each (i) : a ≤ M i+g*(if i ∈ B then x i else 0) := by
    by_cases hh : M i<a
    · have h := lower_margin f w S hg i
      simp [B,hh,x]
      linarith
    · simp [B,hh,le_of_not_gt hh]
  have low := sum_le_sum (s := F) (fun i _ => each i)
  rw [sum_add_distrib,← mul_sum] at low
  have bound : (∑ i ∈ F, if i ∈ B then x i else 0) ≤ ∑ i ∈ B, x i := by
    rw [← sum_filter,filter_mem_eq_inter]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => abs_nonneg _)
  have small := (div_le_div_of_nonneg_right bound (Nat.cast_nonneg n)).trans (subset_abs (cueNoise w S) B hn)
  change _ ≤ √(marginFraction f w S g a * noisePower w S) at small
  have scaled := div_le_div_of_nonneg_right low (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  simp only [sum_const,nsmul_eq_mul,add_div,mul_div_assoc] at scaled
  change _ ≤ (∑ i ∈ F,M i)/_
  rw [mul_comm a]
  nlinarith [mul_le_mul_of_nonneg_left small hg,show (F.card:ℝ)/n*a = F.card*(a/n) by ring]

theorem residual_pair (w : Disorder n p) (z s : Spins n) {δ : ℝ} (hδ : 0 ≤ δ) (hn : 0<n)
    (h : ‖vec (residual z w)‖^2 ≤ n*δ^2) :
    |Cue.pair (supportedFlip z s) (residual z w)| ≤ (n:ℝ)*δ := by
  have hdot : Cue.pair (supportedFlip z s) (residual z w) =
      inner ℝ (vec (supportedFlip z s)) (vec (residual z w)) := by simp [Cue.pair,PiLp.inner_apply,vec,mul_comm]
  have h1 : ‖vec (supportedFlip z s)‖ ≤ √(n:ℝ) := by
    apply le_sqrt_of_sq_le
    rw [support_norm]
    exact_mod_cast card_finset_fin_le _
  have h2 : ‖vec (residual z w)‖ ≤ √(n:ℝ)*δ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hδ)).mp
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg n)]
    exact h
  rw [hdot]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul h1 h2 (norm_nonneg _) (sqrt_nonneg _)).trans_eq
  rw [← mul_assoc,← sq,sq_sqrt (Nat.cast_nonneg n)]

theorem energy_control (w : Disorder n p) (z s : Spins n) (F : Finset (Fin n)) (hF : defects z s ⊆ F)
    {k : ℝ} (hspec : ‖bankMap w.1 F‖^2 ≤ k*n) (hn : 0<n) :
    Cue.pair (supportedFlip z s) (Cue.applyK (feedback w) (supportedFlip z s)) ≤ k*(defects z s).card := by
  have hh := restricted_energy w F (supportedFlip z s) (fun j hj => support_vanish s z j (fun h => hj (hF h)))
  rw [support_norm] at hh
  apply hh.trans
  have h := mul_le_mul_of_nonneg_left hspec (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [show (n:ℝ)⁻¹*(k*n)=k by field_simp] at h
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem power_control (w : Disorder n p) (z s : Spins n) {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) (hn : 0<n)
    (hspec : ‖bankMap w.1 (defects z s)‖^2 ≤ k*n) (hglob : ‖bankMap w.1 univ‖^2 ≤ L*n) :
    ‖vec (Cue.applyK (feedback w) (supportedFlip z s))‖^2 ≤ (L*k)*(defects z s).card := by
  have h := restricted_response w (defects z s) (supportedFlip z s) (support_vanish s z)
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [mul_pow,support_norm] at hp
  apply hp.trans
  have hh := mul_le_mul hglob hspec (sq_nonneg _) (mul_nonneg hL (Nat.cast_nonneg n))
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ)⁻¹)
  rw [show ((n:ℝ)⁻¹)^2*(L*n*(k*n))=L*k by field_simp] at hh'
  rw [mul_assoc ((n:ℝ)⁻¹ ^ 2)]
  exact mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)
end
end Cue.Routing
