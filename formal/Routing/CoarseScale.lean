module
public import Routing.Margins
public import Routing.Restricted
@[expose] public section
namespace Cue.Routing
open Filter Set Real
open scoped Topology
noncomputable section

def radius (k α : ℝ) := exp (-k/α)

theorem radius_pos (k α : ℝ) : 0 < radius k α := exp_pos _

theorem exp_scaled (j : ℕ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun α : ℝ => (α⁻¹)^j*radius k α) (𝓝[>] 0) (𝓝 0) := by
  have htop : Tendsto (fun α : ℝ => k*α⁻¹) (𝓝[>] 0) atTop := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hk
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp htop).const_mul ((k^j)⁻¹)
  rw [mul_zero] at h
  apply h.congr' (.of_forall fun α => ?_)
  dsimp [radius]
  rw [mul_pow,div_eq_mul_inv,neg_mul,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hk.ne'),one_mul]

theorem radius_zero {k : ℝ} (hk : 0 < k) : Tendsto (radius k) (𝓝[>] 0) (𝓝 0) := by
  simpa using exp_scaled 0 hk

theorem restricted_small {k : ℝ} (hk : 0<k) :
    Tendsto (fun α => restrictedCoeff (radius k α)/α^4) (𝓝[>] 0) (𝓝 0) := by
  have h := ((exp_scaled 4 hk).const_mul 48).add ((exp_scaled 5 hk).const_mul (16*k))
  simp only [mul_zero,add_zero] at h
  apply h.congr' (.of_forall fun α => ?_)
  simp [restrictedCoeff,radius,div_eq_mul_inv,Real.log_exp]
  ring

theorem restricted_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun α => restrictedCoeff (radius k α)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have h := (restricted_small hk).mul (hid.pow 4)
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with α (ha : 0 < α)
  exact div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')

theorem tail_radius {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), upperTail (b/√α) ≤ (radius (b^2/8) α)^4 := by
  have hu := threshold_infty hb
  have hm := (mills_ratio.comp hu).eventually_lt_const (show (1:ℝ)<2 by norm_num)
  filter_upwards [hm,hu.eventually (eventually_gt_atTop (2*(√(2*π))⁻¹)),self_mem_nhdsWithin] with α hh hbig (ha : 0 < α)
  let u := b/√α
  have hpos : 0 < u := by dsimp [u]; positivity
  change upperTail u/(density u/u) < 2 at hh
  have hh' := (div_lt_iff₀ (div_pos (density_strict_pos u) hpos)).mp hh
  have hcoeff : 2*(√(2*π))⁻¹/u ≤ 1 := (div_le_one hpos).mpr hbig.le
  calc
    _ ≤ 2*(density u/u) := hh'.le
    _ = (2*(√(2*π))⁻¹/u)*exp (-(u^2)/2) := by rw [density_formula]; ring
    _ ≤ exp (-(u^2)/2) := mul_le_of_le_one_left (exp_pos _).le hcoeff
    _ = _ := by
      unfold radius u
      rw [div_pow,sq_sqrt ha.le,← Real.exp_nat_mul]
      congr 1
      ring
end
end Cue.Routing
