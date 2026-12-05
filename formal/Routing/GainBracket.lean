module
public import Routing.RivalShell
@[expose] public section
namespace Cue.Routing
open Finset Filter Set Real
open scoped Topology
noncomputable section

theorem stable_gain_bound {n p} (w : Disorder n p) (S : Mask n) (t : Spins n) {g η δ : ℝ}
    (hg : 0≤g) (hδ : 0≤δ) (hn : 0<n) (hs : Stable w S g t)
    (hglob : ‖bankMap w.1 Finset.univ‖^2 ≤ (1+η)*n)
    (hres : ‖vec (residual (target w) w)‖^2 ≤ n*δ^2) :
    let r := distanceRate (target w) t
    (g-1)*r ≤ 2*η*r+δ+g*√(r*noisePower w S) := by
  let z := target w
  let F := defects z t
  let r := distanceRate z t
  have lb := sum_le_sum (s := F) (fun i _ => lower_margin .ground w S hg i)
  change (∑ i ∈ F, ((1+g)-g*|cueNoise w S i|)) ≤ ∑ i ∈ F, margin z w S g i at lb
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at lb
  have v := (abs_le.mp (residual_pair w z t hδ hn hres)).1
  have eb := energy_control w z t Finset.univ (subset_univ _) hglob hn
  have st := stable_defect_sum w S g t z hs
  change _ ≤ (1+η)*F.card at eb
  have raw : (g-1)*F.card ≤ 2*η*F.card+n*δ+g*(∑ i ∈ F, |cueNoise w S i|) := by linarith only [lb,v,eb,st]
  have norm := div_le_div_of_nonneg_right raw (Nat.cast_nonneg n : (0:ℝ)≤(n:ℝ))
  have cs := mul_le_mul_of_nonneg_left (subset_abs (cueNoise w S) F hn) hg
  change _ ≤ g*√(r*noisePower w S) at cs
  simp only [add_div,mul_div_assoc,show (n:ℝ)*δ/n=δ by field_simp] at norm
  change (g-1)*((F.card:ℝ)/n) ≤ 2*η*(F.card/n)+δ+_
  linarith only [norm,cs,show (n:ℝ)*(δ/n)=δ by field_simp]

theorem upper_gain_bracket (D : Designs) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ g : ℝ, 1+6*√α ≤ g →
      ∀ᶠ s in typical (D.other α), ∀ t, Stable s.2 (D.first α s.1) g t →
        distanceRate (target s.2) t ≤ 1/10 := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hs : Tendsto (fun α : ℝ => √α) (𝓝[>] 0) (𝓝 0) := by simpa only [Function.comp_apply,Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hid
  filter_upwards [hs.eventually_lt_const (show (0:ℝ)<1/30 by norm_num),self_mem_nhdsWithin] with α hsmall (ha : 0<α) g lower
  have hs0 := sqrt_pos_of_pos ha
  have gap : 0<g-1 := by linarith
  have hg : 0<g := by linarith
  let η := (g-1)/32
  let δ := (g-1)/1600
  have hη : 0<η := by dsimp [η]; positivity
  have hδ : 0<δ := by dsimp [δ]; positivity
  have gain : g*√α≤(g-1)/5 := by nlinarith only [lower,mul_le_mul_of_nonneg_left hsmall.le gap.le]
  filter_upwards [typical_global D ha hη,typical_residual D .allStable ha hδ,
    (concentrate_iff.mp (power_concentrates D ha)).eventually_lt_const (show α<(3/2)*α by linarith),
    (typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s gl res pow hn t st
  let r := distanceRate (target s.2) t
  have h := stable_gain_bound s.2 _ t hg.le hδ.le hn st gl res
  by_contra! bad
  change (1:ℝ)/10<r at bad
  have hr : 0<r := by linarith
  have rt : √(r*noisePower s.2 (D.first α s.1)) ≤ 4*√α*r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have rr : 3/2≤16*r := by linarith
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rr ha.le) hr.le
    have h2 := mul_le_mul_of_nonneg_left pow.le hr.le
    rw [mul_pow,mul_pow,sq_sqrt ha.le]
    nlinarith only [h1,h2]
  change (g-1)*r ≤ 2*η*r+δ+g*√(r*noisePower s.2 (D.first α s.1)) at h
  dsimp only [η,δ] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left rt hg.le,mul_le_mul_of_nonneg_right gain hr.le,
    mul_lt_mul_of_pos_left bad gap,gap]
end
end Cue.Routing
