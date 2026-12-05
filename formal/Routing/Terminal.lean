module
public import Routing.RivalShell
public import Routing.TerminalBand
public import Routing.LayoutLaws
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set
open scoped Topology
noncomputable section

theorem coarse_law (D : Designs) {f g} (hg : allowed f g) : CoarseLaw D f g := by
  by_cases h : f=.fromRival
  · subst f; exact rival_coarse D hg
  · exact target_coarse D hg h

theorem relative_endpoint {n p : ℕ} (w : Disorder n p) (S : Mask n) (g : ℝ) (f : Family) (t : Spins n)
    (hs : Stable w S g t) {a e Q R : ℝ} (ha : 0<a) (he : 0<e) (hsmall : e≤1/16) (hq : 0<Q) (hn : 0<n)
    (hK : 16*restrictedCoeff R ≤ e*a^2)
    (hcoarse : ((defects (reference f w) t).card:ℝ) ≤ R*n)
    (hband : bandSize f w S g a ≤ e*Q*n)
    (hres : ‖vec (residual (reference f w) w)‖^2 ≤ n*(e*Q*a^2/2))
    (hglob : ‖bankMap w.1 Finset.univ‖^2 ≤ 2*n)
    (hrest : ∀ F : Finset (Fin n), (F.card:ℝ) ≤ R*n → ‖bankMap w.1 F‖^2 ≤ restrictedCoeff R*n)
    (hpred : |((predicted (reference f w) w S g).card:ℝ)/(n*Q)-1|≤e) :
    let F := defects (reference f w) t
    let L := predicted (reference f w) w S g
    symCount F L/(n*Q) ≤ 5*e ∧ |(F.card:ℝ)/(n*Q)-1| ≤ 11*e := by
  let z := reference f w
  let F := defects z t
  let L := predicted z w S g
  let N := (n:ℝ)*Q
  have hN : 0<N := mul_pos (Nat.cast_pos.mpr hn) hq
  have spec := hrest F hcoarse
  have hkn : 0≤restrictedCoeff R := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans spec) (Nat.cast_pos.mpr hn)
  have power := power_control w z t hkn (by norm_num : (0:ℝ)≤2) hn spec hglob
  have cover := finite_site_cover w S g z t hs ha
  change a^2*symCount F L ≤ a^2*bandSize f w S g a + _ + _ at cover
  have normCover : symCount F L ≤ 2*e*N+e*F.card := by
    apply le_of_mul_le_mul_left (a := a^2) _ (sq_pos_of_pos ha)
    have h1 := mul_le_mul_of_nonneg_left hband (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg F.card : (0:ℝ)≤(F.card:ℝ))
    change _ ≤ 2*restrictedCoeff R*F.card at power
    dsimp only [N]
    nlinarith only [h1,h2,power,cover,hres]
  have dev := card_inter_deviation F F L L
  simp only [Finset.inter_self] at dev
  have diff : |(F.card:ℝ)/N-L.card/N|≤2*(symCount F L/N) := by
    rw [← sub_div,abs_div,abs_of_pos hN]
    convert div_le_div_of_nonneg_right dev hN.le using 1
    ring
  have lin : symCount F L/N ≤ 2*e+e*((F.card:ℝ)/N) := by
    apply (div_le_iff₀ hN).mpr
    convert normCover using 1
    field_simp
  exact relative_bootstrap he.le hsmall (div_nonneg (Nat.cast_nonneg _) hN.le) lin hpred diff

set_option maxHeartbeats 900000 in
theorem site_law (D : Designs) {f g} (hg : allowed f g) : SiteLaw D f g := by
  intro ε hε
  let e := min (1/16:ℝ) (ε/12)
  have he : 0<e := lt_min (by norm_num) (by positivity)
  have hsmall : e≤1/16 := min_le_left _ _
  have hεe : e≤ε/12 := min_le_right _ _
  have hk := exponent_pos hg
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have small := (restricted_small hk).eventually_lt_const (show (0:ℝ)<e/16 by positivity)
  apply rare_from_typical (p := D.other) (P := fun α s =>
    ∃ t, member f s.2 (D.first α s.1) g t ∧
      (symCount (defects (reference f s.2) t) (predicted (reference f s.2) s.2 (D.first α s.1) g)/(s.1*q α g f) > ε ∨
      |((defects (reference f s.2) t).card:ℝ)/(s.1*q α g f)-1| > ε))
  filter_upwards [coarse_law D hg,typical_band D f hg he,small,(radius_zero hk).eventually_lt_const zero_lt_one,self_mem_nhdsWithin] with α hcoarse hband hsmallK hR (ha : 0<α)
  let Q := q α g f
  let R := radius (exponent f g) α
  have hq : 0<Q := q_pos _ _ _
  have hK : 16*restrictedCoeff R ≤ e*(α^2)^2 := by
    have h := (div_lt_iff₀ (pow_pos ha 4)).mp hsmallK
    change restrictedCoeff R < _ at h
    nlinarith
  let δ := √(e*Q*(α^2)^2/2)
  have hδ : 0<δ := Real.sqrt_pos_of_pos (by positivity)
  filter_upwards [hcoarse,hband,typical_prediction D f hg ha he,typical_residual D f ha hδ,
    typical_global D ha zero_lt_one,typical_restricted D ha (radius_pos _ _) hR.le,
    (typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s coarse band pred res glob rest hn fail
  obtain ⟨t,ht,bad⟩ := fail
  have res' : ‖vec (residual (reference f s.2) s.2)‖ ^ 2 ≤ s.1 * (e*Q*(α^2)^2/2) := by
    simpa only [δ,Real.sq_sqrt (show 0≤e*Q*(α^2)^2/2 by positivity)] using res
  have gl : ‖bankMap s.2.1 Finset.univ‖^2 ≤ 2*s.1 := by simpa only [one_add_one_eq_two] using glob
  obtain ⟨loc,den⟩ := relative_endpoint s.2 (D.first α s.1) g f t (member_stable f _ _ _ ht) (sq_pos_of_pos ha)
    he hsmall hq hn hK (coarse t ht) band res' gl rest pred
  rcases bad with b | b
  · exact (not_lt_of_ge (loc.trans (by linarith only [hεe,he]))) b
  · exact (not_lt_of_ge (den.trans (by linarith only [hεe,he]))) b

theorem terminal_theorem : TerminalTheorem :=
  ⟨fun D _ _ hg => site_law D hg,fun D _ hg => barrier_law D hg,fun D _ hg => strong_gain_law D hg⟩

theorem routing_theorem : RoutingTheorem := routing_given_sites terminal_theorem.1

theorem allocation_theorem : AllocationTheorem := allocation_given_sites terminal_theorem.1
end
end Cue.Routing
