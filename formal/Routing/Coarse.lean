module
public import Routing.CoarseScale
public import Routing.PhysicalTypical
public import Routing.FiniteReadout
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set
open scoped Topology
noncomputable section

def cost {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (z t : Spins n) :=
  (∑ i ∈ defects z t, margin z w S g i) + Cue.pair (supportedFlip z t) (residual z w)

theorem typical_cost (D : Designs) (f : Family) {α g a R : ℝ} (hg : 0<g) (ha : 0<α)
    (ha2 : α<2) (hr : 0<R) (hal : a≤leastMargin f g) (hm : marginMass f g α a ≤ R^4) :
    ∀ᶠ s in typical (D.other α), ∀ t : Spins s.1,
      a*(defects (reference f s.2) t).card-(2*g+1)*R^2*s.1 ≤
        cost s.2 (D.first α s.1) g (reference f s.2) t := by
  have low := (concentrate_iff.mp (margin_lln D f hg ha a)).eventually_lt_const
    (show marginMass f g α a < 2*R^4 by linarith [pow_pos hr 4])
  filter_upwards [low,(concentrate_iff.mp (power_concentrates D ha)).eventually_lt_const ha2,
    typical_residual D f ha (sq_pos_of_pos hr),(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hlow hp hv hn t
  let z := reference f s.2
  let F := defects z t
  let S := D.first α s.1
  have hm0 : 0 ≤ marginFraction f s.2 S g a := by unfold marginFraction; positivity
  have bound : √(marginFraction f s.2 S g a * noisePower s.2 S) ≤ 2*R^2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_left hp.le hm0
    change marginFraction f s.2 S g a < _ at hlow
    nlinarith
  have tm := truncated_margin f s.2 S hg.le hal F hn
  have v := (abs_le.mp (residual_pair s.2 z t (sq_nonneg R) hn hv)).1
  have lin : a*((F.card:ℝ)/s.1)-g*(2*R^2) ≤ (∑ i ∈ F, margin z s.2 S g i)/s.1 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left bound hg.le]) tm
  have raw := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp lin
  rw [sub_mul, mul_assoc a,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at raw
  change a*F.card-(2*g+1)*R^2*s.1 ≤ (∑ i ∈ F, margin z s.2 S g i)+_
  linarith only [raw,v]

def base : Family → ℝ
  | .ground => 1
  | .allStable => 2
  | .fromRival => 0

def cut (f : Family) (g : ℝ) := (leastMargin f g + base f)/2
def exponent (f : Family) (g : ℝ) := (((leastMargin f g-cut f g)/g)^2)/8

theorem cut_gap {f g} (hg : allowed f g) :
    0≤base f ∧ base f < cut f g ∧ cut f g < leastMargin f g := by
  cases f with
  | ground | allStable => simp only [cut,base,leastMargin,allowed] at *; exact ⟨by norm_num,by linarith,by linarith⟩
  | fromRival => obtain ⟨_,hu⟩ := hg; exact ⟨le_rfl,by change 0 < (1-g+0)/2; linarith,by change (1-g+0)/2 < 1-g; linarith⟩

theorem exponent_pos {f g} (hg : allowed f g) : 0 < exponent f g := by
  have h := div_pos (sub_pos.mpr (cut_gap hg).2.2) (allowed_pos hg)
  unfold exponent
  positivity

def CoarseLaw (D : Designs) (f : Family) (g : ℝ) :=
  ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ s in typical (D.other α), ∀ t,
    member f s.2 (D.first α s.1) g t →
      ((defects (reference f s.2) t).card:ℝ) ≤ radius (exponent f g) α*s.1

theorem target_coarse (D : Designs) {f g} (hg : allowed f g) (ht : f≠.fromRival) : CoarseLaw D f g := by
  let a := cut f g
  let b := base f
  let k := exponent f g
  let η := (a-b)/8
  obtain ⟨hb,gap,hal⟩ := cut_gap hg
  have he : 0<η := by dsimp [η,a,b]; linarith
  have hb2 : b≤2 := by cases f <;> norm_num [b,base]
  have hc : 0 < a-b*(1+η) := by
    change b<a at gap
    have hn := mul_le_mul_of_nonneg_right hb2 he.le
    dsimp only [η] at hn ⊢
    nlinarith
  have hp := allowed_pos hg
  have hr := radius_zero (exponent_pos hg)
  have rt := (hr.const_mul (2*g+1)).eventually_lt_const (show (2*g+1)*0<a-b*(1+η) by linarith)
  have tails := tail_radius (div_pos (sub_pos.mpr hal) hp)
  filter_upwards [rt,tails,self_mem_nhdsWithin,(tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (show (0:ℝ)<2 by norm_num)] with α hR hm (ha : 0<α) h2
  let R := radius k α
  have hr0 : 0<R := radius_pos _ _
  have mass := (lower_mass_le f g α a hp).trans hm
  filter_upwards [typical_cost D f hp ha h2 hr0 hal.le mass,typical_global D ha he,
    (typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hl hgl hn t hmem
  let z := reference f s.2
  let F := defects z t
  have eb := energy_control s.2 z t Finset.univ (subset_univ _) hgl hn
  have ub : cost s.2 (D.first α s.1) g z t ≤ b*(1+η)*F.card := by
    cases f with
    | ground =>
      have en := energy_defects s.2 (D.first α s.1) g t z
      have hh := hmem z
      change (H _ _ _ t-H _ _ _ z)/2 = cost _ _ _ z t - _ at en
      change _ ≤ 1*(1+η)*F.card
      linarith
    | allStable =>
      have hh := stable_defect_sum s.2 (D.first α s.1) g t z hmem
      unfold cost
      change _ ≤ 2*(1+η)*F.card
      linarith
    | fromRival => exact False.elim (ht rfl)
  have lb := hl t
  change a*F.card-(2*g+1)*R^2*s.1 ≤ _ at lb
  change (F.card:ℝ) ≤ R*s.1
  apply (le_of_mul_le_mul_left (a := a-b*(1+η)) _ hc)
  have hmult := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR.le hr0.le) (Nat.cast_nonneg s.1 : (0:ℝ)≤(s.1:ℝ))
  change _ ≤ _ at hmult
  nlinarith only [lb,ub,hmult]
end
end Cue.Routing
