module
public import Routing.Coarse
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set
open scoped Topology
noncomputable section

def bandSize {n p} (f : Family) (w : Disorder n p) (S : Mask n) (g t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i => |margin (reference f w) w S g i| ≤ t).card:ℝ)

theorem finite_band {n p} (f : Family) (w : Disorder n p) (S : Mask n) (g : ℝ) {t : ℝ} (ht : 0<t) :
    bandSize f w S g t/n ≤ marginFraction f w S g (2*t)-marginFraction f w S g (-2*t) := by
  let M := margin (reference f w) w S g
  let B := Finset.univ.filter fun i => |M i|≤t
  let L := Finset.univ.filter fun i => M i< -2*t
  let U := Finset.univ.filter fun i => M i<2*t
  have dis : Disjoint B L := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hb := (abs_le.mp (Finset.mem_filter.mp hi).2).1
    have hl := (Finset.mem_filter.mp hj).2
    change M i < -2*t at hl
    change -t ≤ M i at hb
    linarith
  have sub : B ∪ L ⊆ U := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with h | h
    · exact ((abs_le.mp (mem_filter.mp h).2).2).trans_lt (by linarith)
    · exact (mem_filter.mp h).2.trans (by linarith)
  have h := Finset.card_le_card sub
  rw [card_union_of_disjoint dis] at h
  have h' : (B.card:ℝ)+L.card ≤ U.card := by exact_mod_cast h
  change (B.card:ℝ)/n≤(U.card:ℝ)/n-(L.card:ℝ)/n
  linarith only [show (B.card:ℝ)/n+L.card/n≤U.card/n by rw [← add_div]; exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)]

theorem typical_band (D : Designs) (f : Family) {g e : ℝ} (hg : allowed f g) (he : 0<e) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ s in typical (D.other α),
      bandSize f s.2 (D.first α s.1) g (α^2) ≤ e*q α g f*s.1 := by
  have h := (band_relative f hg 2).sub (band_relative f hg (-2))
  have hp := allowed_pos hg
  filter_upwards [h.eventually_lt_const (show (1:ℝ)-1<e by linarith),self_mem_nhdsWithin] with α hα (ha : 0<α)
  have hq := q_pos α g f
  have gap : marginMass f g α (2*α^2)-marginMass f g α (-2*α^2)<e*q α g f := by
    apply (div_lt_iff₀ hq).mp
    simpa only [sub_div] using hα
  have high := concentrate_iff.mp (margin_lln D f hp ha (2*α^2))
  have low := concentrate_iff.mp (margin_lln D f hp ha (-2*α^2))
  filter_upwards [(high.sub low).eventually_lt_const gap,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp ((finite_band f s.2 _ g (sq_pos_of_pos ha)).trans hs.le)

theorem typical_prediction (D : Designs) (f : Family) {g α e : ℝ} (hg : allowed f g) (ha : 0<α) (he : 0<e) :
    ∀ᶠ s in typical (D.other α), |((predicted (reference f s.2) s.2 (D.first α s.1) g).card:ℝ)/(s.1*q α g f)-1| ≤ e := by
  have hq := q_pos α g f
  have h := (concentrate_iff.mp (predicted_lln D f (allowed_pos hg) ha)).div_const (q α g f)
  rw [div_self hq.ne'] at h
  filter_upwards [Metric.tendsto_nhds.mp h e he] with s hs
  simpa only [Real.dist_eq,div_div] using hs.le

/-- Close the feedback estimate with the observed defect count on its right hand side. -/
theorem relative_bootstrap {d x y e : ℝ} (he : 0≤e) (hsmall : e≤1/16)
    (hd : 0≤d) (h : d≤2*e+e*x) (hy : |y-1|≤e) (hxy : |x-y|≤2*d) :
    d≤5*e ∧ |x-1|≤11*e := by
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  obtain ⟨hxl,hxu⟩ := abs_le.mp hxy
  have hx : x≤1+e+2*d := by linarith
  have ed := mul_le_mul_of_nonneg_right hsmall hd
  have ee := mul_le_mul_of_nonneg_right hsmall he
  have dd : d≤5*e := by nlinarith [mul_le_mul_of_nonneg_left hx he]
  exact ⟨dd,abs_le.mpr ⟨by linarith,by linarith⟩⟩
end
end Cue.Routing
