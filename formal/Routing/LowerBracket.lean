module
public import Routing.GainBracket
@[expose] public section
namespace Cue.Routing
open Finset Filter Real Set
open scoped Topology
noncomputable section

theorem tail_exp_bound : ∀ᶠ u : ℝ in atTop, upperTail u ≤ exp (-(u^2)/2) := by
  filter_upwards [mills_ratio.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_gt_atTop (2*(√(2*π))⁻¹),eventually_gt_atTop (0:ℝ)] with u hm hc hu
  have hh := (div_lt_iff₀ (div_pos (density_strict_pos u) hu)).mp hm
  calc
    _ ≤ 2*(density u/u) := hh.le
    _ = (2*(√(2*π))⁻¹/u)*exp (-(u^2)/2) := by rw [density_formula]; ring
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le ((div_le_one hu).mpr hc.le)

theorem triangle_rate {n} (z s t : Spins n) :
    distanceRate z t ≤ distanceRate z s+distanceRate s t := by
  have sub : defects z t ⊆ defects z s ∪ defects s t := by
    intro i hi
    have h := (mem_filter.mp hi).2
    by_cases eq : s i=z i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun h' => h (h'.trans eq)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
  unfold distanceRate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem lower_gain_bracket (D : Designs) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ g : ℝ, 0<g → g≤1-6*√(α*log (1/α)) →
      ∀ᶠ s in typical (D.other α), ∀ t, member .fromRival s.2 (D.first α s.1) g t →
        1/10 < distanceRate (target s.2) t := by
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hs : Tendsto (fun α : ℝ => √α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,sqrt_zero] using (continuous_sqrt.tendsto 0).comp hid
  have hl : Tendsto (fun α : ℝ => log (1/α)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hu := (Real.tendsto_sqrt_atTop.comp hl).const_mul_atTop (show (0:ℝ)<3 by norm_num)
  have hlogs : Tendsto (fun α : ℝ => log α * √α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1/2 by norm_num)
  have hc := (hs.const_mul 48).sub (hlogs.const_mul 16)
  filter_upwards [hu.eventually tail_exp_bound,hl.eventually (eventually_gt_atTop (1:ℝ)),
    hc.eventually_lt_const (show (48:ℝ)*0-16*0<1 by norm_num),hs.eventually_lt_const (show (0:ℝ)<1/16 by norm_num),
    hid.eventually_lt_const (show (0:ℝ)<1/8 by norm_num),self_mem_nhdsWithin] with α htail hlog hcoef hs16 h8 (ha : 0<α) g hg gain
  let a := (1-g)/2
  let L := log (1/α)
  have hL : 1<L := hlog
  have hs0 := sqrt_pos_of_pos ha
  have hL1 : 1≤√L := by apply (le_sqrt_of_sq_le _); linarith
  have hga : 3*√α*√L ≤ a := by rw [sqrt_mul ha.le] at gain; dsimp [a,L]; linarith
  have ha3 : 3*√α≤a := by nlinarith only [mul_le_mul_of_nonneg_left hL1 hs0.le,hga]
  have ha0 : 0<a := by linarith
  have g1 : g<1 := by dsimp [a] at ha0; linarith
  have hal : a≤leastMargin .fromRival g := by change a≤1-g; dsimp [a]; linarith
  have mass : marginMass .fromRival g α a ≤ α^4 := by
    have u : 3*√L ≤ ((leastMargin .fromRival g-a)/g)/√α := by
      apply (le_div_iff₀ hs0).mpr
      apply (le_div_iff₀ hg).mpr
      change _≤1-g-a
      have h := mul_le_mul_of_nonneg_left g1.le (show 0≤3*√L*√α by positivity)
      dsimp [a] at hga ⊢
      nlinarith only [hga,h]
    have tail := (lower_mass_le .fromRival g α a hg).trans ((tail_strictAnti.antitone u).trans htail)
    apply tail.trans
    change exp (-((3*√L)^2)/2) ≤ α^4
    rw [mul_pow,sq_sqrt (by linarith : 0≤L),← exp_log ha,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simp only [L,one_div,log_inv]
    have hl0 : 0≤ - log α := by simpa [L,one_div,log_inv] using (show 0≤L by linarith)
    linarith
  have hK : restrictedCoeff α<a/2 := by
    have h := mul_lt_mul_of_pos_right hcoef hs0
    change (48*√α-16*(log α*√α))*√α < 1*√α at h
    unfold restrictedCoeff
    nlinarith only [h,ha3,sq_sqrt ha.le,hs0,show (48*√α-16*(log α*√α))*√α=(48-16*log α)*α by rw [show (48*√α-16*(log α*√α))*√α=(48-16*log α)*(√α)^2 by ring,sq_sqrt ha.le]]
  have small : (2*g+1)*α<a/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right g1.le ha.le,mul_lt_mul_of_pos_left hs16 hs0,sq_sqrt ha.le,ha3,hs0]
  have sh := shell_at D hg ha (by linarith) ha (by linarith) hal ha0 mass hK small
  have sep := (concentrate_iff.mp (separation (D.other α))).eventually_const_lt (show (3:ℝ)/8<1/2 by norm_num)
  filter_upwards [sh,sep,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s shell sep hn t mem
  have h := reachable_inside s.2 (D.first α s.1) g (rival s.2) shell.1 (fun t eq => by
    have h := shell.2 t eq
    have pos : 0<a*α/8*(s.1:ℝ) := by positivity
    linarith) mem.1
  have dr : distanceRate (rival s.2) t≤α := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ((show ((defects (rival s.2) t).card:ℝ) ≤ ⌊α*s.1⌋₊ by exact_mod_cast h.le).trans (Nat.floor_le (by positivity)))
  have sym : distanceRate t (target s.2)=distanceRate (target s.2) t := by
    have eq : defects t (target s.2)=defects (target s.2) t := by ext i; simp [defects,ne_comm]
    simp only [distanceRate,eq]
  have triangle := triangle_rate (rival s.2) t (target s.2)
  rw [sym] at triangle
  linarith
end
end Cue.Routing
