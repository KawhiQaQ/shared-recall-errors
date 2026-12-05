module
public import Routing.ReadoutLimit
@[expose] public section
namespace Cue.Routing
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

theorem memory_scale {D : Designs} (C : CommonChange D) {α : ℝ} (ha : 0<α) :
    Tendsto (fun n => (C.k α n:ℝ)/((D.other α n:ℝ)+1)) atTop (𝓝 (C.delta α/α)) := by
  apply ((C.inside α ha).div (D.load α ha) ha.ne').congr'
  filter_upwards [(D.fanIn_infty α ha).eventually (eventually_gt_atTop (0:ℕ))] with n hn
  change ((_ / (D.fanIn α n:ℝ)) / ((_+1)/(D.fanIn α n:ℝ)))=_
  field_simp

theorem common_silent {D : Designs} (C : CommonChange D) {f g c} (hg : allowed f g) (ht : f≠.fromRival)
    (hc : 0≤c) (h : Tendsto (fun α => C.delta α/α) (𝓝[>] 0) (𝓝 c)) :
    SilentAt D f g (fun α => q α g f) (kernel (coeff g f) c) :=
  target_silent D hg ht ((routing_theorem D f g hg C).1 c hc h)

theorem divergent_silent {D : Designs} (C : CommonChange D) {f g} (hg : allowed f g) (ht : f≠.fromRival)
    (h : Tendsto (fun α => C.delta α/α) (𝓝[>] 0) atTop) : SilentAt D f g (fun α => q α g f) 0 :=
  target_silent D hg ht ((routing_theorem D f g hg C).2 h)

theorem allocated_silent {m} {D : Designs} (C : Classes D m) {f g} (hg : allowed f g) (ht : f≠.fromRival) :
    let b := coeff g f
    let v := ∑ j, C.weight j*kernel b (C.limit j)
    SilentAt D f g (fun α => q α g f) v ∧ kernel b (∑ j, C.weight j*C.limit j) ≤ v ∧
      (kernel b (∑ j, C.weight j*C.limit j) = v ↔ ∀ i j, C.limit i=C.limit j) := by
  have h := allocation_theorem m D f g hg C
  exact ⟨target_silent D hg ht h.1,h.2⟩

theorem vanishing_density (D : Designs) {f g} (hg : allowed f g) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ r in ordered D, ∀ t, member f r.2.2 (D.first r.1 r.2.1) g t →
      distanceRate (reference f r.2.2) t≤ε := by
  apply ordered_from_typical
  filter_upwards [coarse_law D hg,(radius_zero (exponent_pos hg)).eventually_lt_const he] with α hc hε
  filter_upwards [hc,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn t ht
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hn)).2 (hs t ht)).trans hε.le

theorem normal_quartile : ∃! u : ℝ, upperTail u=1/4 := by
  have h0 : Tendsto upperTail atTop (𝓝 0) := tendsto_integral_Ioi_zero (f := density) (μ := volume) tendsto_id
  obtain ⟨x,hx,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and (h0.eventually_lt_const (show (0:ℝ)<1/4 by norm_num))).exists
  have cont : Continuous upperTail := continuous_iff_continuousAt.mpr fun t => (tail_derivative t).continuousAt
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc' hx.le cont.continuousOn (show (1/4:ℝ)∈Icc (upperTail x) (upperTail 0) from ⟨hv.le,by rw [tail_zero]; norm_num⟩)
  exact ⟨u,hu,fun _ eq => tail_strictAnti.injective (eq.trans hu.symm)⟩

def quartile := Classical.choose normal_quartile.exists

theorem half_scale {b c : ℝ} (hb : 0<b) (hc : 0≤c) :
    kernel b c=1/2 ↔ c=2*quartile^2/b^2 := by
  have hq : upperTail quartile=1/4 := Classical.choose_spec normal_quartile.exists
  have pos : 0<quartile := by
    by_contra! h
    have hh := tail_strictAnti.antitone h
    rw [hq,tail_zero] at hh
    norm_num at hh
  constructor
  · intro h
    have eq := tail_strictAnti.injective (show upperTail (b*√(c/2))=upperTail quartile by unfold kernel at h; linarith)
    have sq := congrArg (fun t : ℝ => t^2) eq
    change (b*√(c/2))^2=quartile^2 at sq
    rw [mul_pow,sq_sqrt (by positivity)] at sq
    apply (eq_div_iff (pow_ne_zero _ hb.ne')).mpr
    linarith
  · rintro rfl
    have eq : b*√((2*quartile^2/b^2)/2)=quartile := by
      rw [show (2*quartile^2/b^2)/2=(quartile/b)^2 by ring,sqrt_sq (div_nonneg pos.le hb.le)]
      field_simp
    rw [kernel,eq,hq]; norm_num

theorem half_retention {D : Designs} (C : CommonChange D) {f g} (hg : allowed f g)
    (h : Tendsto (fun α => C.delta α / α) (𝓝[>] 0) (𝓝 (2*quartile^2/(coeff g f)^2))) :
    RetentionAt D f g (1/2) := by
  have hc : 0≤2*quartile^2/(coeff g f)^2 := by positivity
  simpa only [(half_scale (coeff_pos hg) hc).2 rfl] using (routing_theorem D f g hg C).1 _ hc h
end
end Cue.Routing
