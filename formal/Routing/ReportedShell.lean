module
public import Routing.Truncation
@[expose] public section
namespace Cue.Routing
open Finset Filter Real
open scoped Topology
noncomputable section

theorem hinge_cost {n p} (f : Family) (w : Disorder n p) (S : Mask n) (a g : ℝ) (F : Finset (Fin n)) :
    a*F.card-(∑ i, max 0 (a-margin (reference f w) w S g i)) ≤ ∑ i ∈ F, margin (reference f w) w S g i := by
  let M := margin (reference f w) w S g
  have hs := sum_le_sum (s := F) (fun i _ => le_max_right 0 (a-M i))
  have hu := sum_le_univ_sum_of_nonneg (s := F) (fun i => le_max_left 0 (a-M i))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  change a*F.card-(∑ i, max 0 (a-M i)) ≤ ∑ i ∈ F, M i
  linarith

theorem reported_shell (D : Designs) {g : ℝ} (hg : 0<g) (hg1 : g<1) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), let a := (1-g)/2
      let R := radius ((1-g)^2/(16*g^2)) α
      ∀ᶠ s in typical (D.other α), Shell s.2 (D.first α s.1) g R (a*R/2) := by
  let a := (1-g)/2
  let k := (1-g)^2/(16*g^2)
  let c := g*(√(2*π))⁻¹
  have ha : 0<a := by dsimp [a]; linarith
  have hk : 0<k := by dsimp [k]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hg1)) (by positivity)
  have hc : 0<c := by dsimp [c]; positivity
  have hid : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have small := ((radius_zero hk).const_mul c).eventually_lt_const (show c*0<a/64 by linarith)
  filter_upwards [small,(restricted_zero hk).eventually_lt_const (show 0<a/8 by positivity),
    (radius_zero hk).eventually_lt_const zero_lt_one,hid.eventually_lt_const zero_lt_one,self_mem_nhdsWithin] with α small hK hR h1 (hα : 0<α)
  let R := radius k α
  have hr := radius_pos k α
  have hb : a≤leastMargin .fromRival g := by change a≤1-g; dsimp [a]; linarith
  obtain ⟨T,hT,hu⟩ := truncation_mean D .fromRival hg hα hb
  have gauss : g*√α*density ((leastMargin .fromRival g-a)/(g*√α)) = c*√α*R^2 := by
    rw [density_formula]
    dsimp only [c,R,radius]
    rw [← exp_nat_mul]
    have e : -(((leastMargin .fromRival g-a)/(g*√α))^2)/2 = (2:ℝ)*(-k/α) := by
      unfold leastMargin a k
      rw [div_pow,mul_pow,sq_sqrt hα.le]
      field_simp; ring
    rw [e]; ring
  have sqrt1 : √α ≤ 1 := by simpa only [sqrt_one] using sqrt_le_sqrt h1.le
  have smallT : T<a*R/32 := by
    rw [gauss] at hu
    have h := mul_le_mul_of_nonneg_left sqrt1 hc.le
    have b := mul_le_mul_of_nonneg_right h (sq_nonneg R)
    change c*R<a/64 at small
    nlinarith only [hu,b,mul_lt_mul_of_pos_right small hr,mul_pos ha hr]
  have hsize := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (typical_size (D.other α))
  have hd : 0<a*R/32 := by positivity
  filter_upwards [(concentrate_iff.mp hT).eventually_lt_const smallT,typical_residual D .fromRival hα hd,
    typical_restricted D hα hr hR.le,hsize.eventually (eventually_gt_atTop (2/R)),(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hinge res spec big hn
  have hn' : 0<(s.1:ℝ) := Nat.cast_pos.mpr hn
  change 2/R<(s.1:ℝ) at big
  have large := (div_lt_iff₀ hr).mp big
  let m := ⌊R*s.1⌋₊
  have floorHi : (m:ℝ)≤R*s.1 := Nat.floor_le (by positivity)
  have floorLo := Nat.lt_floor_add_one (R*(s.1:ℝ))
  change _<(m:ℝ)+1 at floorLo
  have half : R*(s.1:ℝ)/2≤(m:ℝ) := by linarith
  have hpos : 0 < m := by exact_mod_cast (show 0<(m:ℝ) by linarith)
  refine ⟨hpos,?_⟩
  intro t eq
  let z := rival s.2
  let F := defects z t
  let S := D.first α s.1
  have margin := hinge_cost .fromRival s.2 S a g F
  change (∑ i, max 0 (a-Cue.Routing.margin z s.2 S g i))/(Fintype.card (Fin s.1):ℝ)<a*R/32 at hinge
  rw [Fintype.card_fin] at hinge
  have lim := (div_lt_iff₀ hn').mp hinge
  have rv := (abs_le.mp (residual_pair s.2 z t hd.le hn res)).1
  change F.card=m at eq
  have ef := energy_control s.2 z t F Finset.Subset.rfl (spec F (by rw [eq]; exact floorHi)) hn
  have en := energy_defects s.2 S g t z
  change _= (∑ i ∈ F, Cue.Routing.margin z s.2 S g i)+_ - _ at en
  change _≤restrictedCoeff R*F.card at ef
  change a*F.card-(∑ i, max 0 (a-Cue.Routing.margin z s.2 S g i)) ≤ ∑ i ∈ F, Cue.Routing.margin z s.2 S g i at margin
  change (a*R/2)*(s.1:ℝ) ≤ H s.2 S g t-H s.2 S g z
  rw [eq] at ef margin
  change restrictedCoeff R < a/8 at hK
  nlinarith only [en,lim,rv,ef,margin,mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg m : (0:ℝ)≤(m:ℝ)),
    mul_le_mul_of_nonneg_left half ha.le,mul_pos (mul_pos ha hr) hn']
end
end Cue.Routing
