module
public import Routing.Coarse
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set
open scoped Topology
noncomputable section

/-- Finite-array certificate with an explicit extensive height. -/
def Shell {n p} (w : Disorder n p) (S : Mask n) (g R h : ℝ) :=
  0 < ⌊R*n⌋₊ ∧ ∀ t, (defects (rival w) t).card = ⌊R*n⌋₊ →
    h*n ≤ H w S g t-H w S g (rival w)

theorem shell_at (D : Designs) {α R g a : ℝ} (hp : 0<g) (hα : 0<α) (h2 : α<2)
    (hr : 0<R) (h1 : R≤1) (hal : a≤leastMargin .fromRival g) (ha0 : 0<a)
    (mass : marginMass .fromRival g α a ≤ R^4) (hK : restrictedCoeff R<a/2) (hsmall : (2*g+1)*R<a/8) :
    ∀ᶠ s in typical (D.other α), Shell s.2 (D.first α s.1) g R (a*R/8) := by
  have hsize := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (typical_size (D.other α))
  filter_upwards [typical_cost D .fromRival hp hα h2 hr hal mass,typical_restricted D hα hr h1,
    hsize.eventually (eventually_gt_atTop (2/R)),(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hl hspec hn2 hn
  let m := ⌊R*s.1⌋₊
  have large : 2 < R*(s.1:ℝ) := by
    change 2/R < (s.1:ℝ) at hn2
    have h := (div_lt_iff₀ hr).mp hn2
    linarith
  have floorHi : (m:ℝ) ≤ R*s.1 := Nat.floor_le (by positivity)
  have floorLo := Nat.lt_floor_add_one (R*s.1)
  change _ < (m:ℝ)+1 at floorLo
  have half : R*(s.1:ℝ)/2 ≤ m := by linarith
  have hposm : 0 < m := by exact_mod_cast (show (0:ℝ)<(m:ℝ) by linarith)
  refine ⟨hposm,?_⟩
  intro t ht
  let F := defects (rival s.2) t
  change F.card=m at ht
  have spec := hspec F (by rw [ht]; exact floorHi)
  have eb := energy_control s.2 (rival s.2) t F Finset.Subset.rfl spec hn
  have en := energy_defects s.2 (D.first α s.1) g t (rival s.2)
  change (_-_)/2=cost _ _ _ _ t - _ at en
  have lb := hl t
  change a*F.card-(2*g+1)*R^2*s.1 ≤ cost s.2 _ _ (rival s.2) t at lb
  change _ ≤ restrictedCoeff R*F.card at eb
  rw [ht] at eb lb
  have ek := mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg m : (0:ℝ)≤(m:ℝ))
  have em := mul_le_mul_of_nonneg_left half (le_of_lt (half_pos ha0))
  have es := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall.le hr.le) (Nat.cast_nonneg s.1 : (0:ℝ)≤(s.1:ℝ))
  change (a*R/8)*s.1 ≤ _
  nlinarith only [en,lb,eb,ek,em,es,mul_nonneg (mul_nonneg ha0.le hr.le) (Nat.cast_nonneg s.1 : (0:ℝ)≤(s.1:ℝ))]

theorem rival_shell (D : Designs) {g} (hg : allowed .fromRival g) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), let R := radius (exponent .fromRival g) α
      0<R ∧ R<1/8 ∧ 0<cut .fromRival g*R/8 ∧
      ∀ᶠ s in typical (D.other α), Shell s.2 (D.first α s.1) g R (cut .fromRival g*R/8) := by
  let f := Family.fromRival
  let a := cut f g
  let k := exponent f g
  obtain ⟨_,gap,hal⟩ := cut_gap hg
  have ha0 : 0<a := gap
  have hp := allowed_pos hg
  have hk := exponent_pos hg
  have tail := tail_radius (div_pos (sub_pos.mpr hal) hp)
  have hlim := radius_zero hk
  have hsmall := (hlim.const_mul (2*g+1)).eventually_lt_const (show (2*g+1)*0<a/8 by linarith)
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  filter_upwards [tail,hsmall,hlim.eventually_lt_const (show (0:ℝ)<1/8 by norm_num),
    (restricted_zero hk).eventually_lt_const (half_pos ha0),hid.eventually_lt_const (show (0:ℝ)<2 by norm_num),self_mem_nhdsWithin] with α hm hsmall h8 hK h2 (hα : 0<α)
  let R := radius k α
  have hr : 0<R := radius_pos _ _
  have h1 : R ≤ 1 := by change R<1/8 at h8; linarith
  have mass := (lower_mass_le f g α a hp).trans hm
  refine ⟨hr,h8,by positivity,?_⟩
  exact shell_at D hp hα h2 hr h1 hal.le ha0 mass hK hsmall

theorem rival_coarse (D : Designs) {g} (hg : allowed .fromRival g) : CoarseLaw D .fromRival g := by
  filter_upwards [rival_shell D hg] with α hh
  let R := radius (exponent .fromRival g) α
  obtain ⟨hr,_,hpos,hShell⟩ := hh
  filter_upwards [hShell,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn t hm
  have h := reachable_inside s.2 (D.first α s.1) g (rival s.2) hs.1 (fun t ht => by
    have he := hs.2 t ht
    have hn' := mul_pos hpos (Nat.cast_pos.mpr hn : 0<(s.1:ℝ))
    linarith) hm.1
  exact (show ((defects (rival s.2) t).card:ℝ) ≤ ⌊R*s.1⌋₊ by exact_mod_cast h.le).trans
    (Nat.floor_le (mul_nonneg hr.le (Nat.cast_nonneg _)))

theorem barrier_law (D : Designs) {g} (hg : allowed .fromRival g) : BarrierLaw D g := by
  filter_upwards [rival_shell D hg] with α hh
  let R := radius (exponent .fromRival g) α
  obtain ⟨hr,h8,hpos,hShell⟩ := hh
  refine ⟨R,⟨hr,h8⟩,_,hpos,?_⟩
  have hd := (concentrate_iff.mp (separation (D.other α))).eventually_const_lt (show (1:ℝ)/4<1/2 by norm_num)
  have event : ∀ᶠ s : Sample (D.other α) in typical (D.other α), ¬ ((∃ t, (defects (rival s.2) t).card=⌊R*s.1⌋₊ ∧ H s.2 (D.first α s.1) g t-H s.2 (D.first α s.1) g (rival s.2)<(cut .fromRival g*R/8)*s.1) ∨ ((defects (rival s.2) (target s.2)).card:ℝ)≤(R+1/8)*s.1) := by
    filter_upwards [hd,hShell,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s sep sh hn bad
    rcases bad with ⟨t,eq,low⟩ | near
    · exact (not_lt_of_ge (sh.2 t eq)) low
    · have hsep := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp sep
      have hR : R+1/8≤1/4 := by change R<1/8 at h8; linarith
      linarith [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg s.1 : (0:ℝ)≤(s.1:ℝ))]
  simpa only [not_not] using typical_iff.mp event

theorem strong_gain_law (D : Designs) {g} (hg : allowed .allStable g) : StrongGainLaw D g := by
  intro ε hε
  filter_upwards [target_coarse D hg (by decide),(radius_zero (exponent_pos hg)).eventually_lt_const hε] with α hl hr
  have h : ∀ᶠ s : Sample (D.other α) in typical (D.other α), ∀ t, Stable s.2 (D.first α s.1) g t →
    ((defects (target s.2) t).card:ℝ)≤ ε*s.1 := by
      filter_upwards [hl] with s hs t ht
      exact (hs t ht).trans (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg _))
  simpa only [not_forall,not_le,exists_prop] using typical_iff.mp h
end
end Cue.Routing
