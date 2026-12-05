module
public import Routing.GaussianPair
public import Routing.Statements
@[expose] public section
namespace Cue.Routing
open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

theorem threshold_infty {b : ℝ} (hb : 0 < b) :
    Tendsto (fun α : ℝ => b/√α) (𝓝[>] 0) atTop := by
  have h := (tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul_atTop hb
  simpa [Function.comp_def,Real.sqrt_inv,div_eq_mul_inv] using h

theorem gaussian_routing_finite {δ : ℝ → ℝ} {b c : ℝ} (hb : 0 < b)
    (h : Tendsto (fun α => δ α/α) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun α => rotatedRetention (b/√α) (√(δ α/(2-δ α)))) (𝓝[>] 0) (𝓝 (kernel b c)) := by
  have ht : Tendsto (fun α => (b/√α)^2*δ α) (𝓝[>] 0) (𝓝 (b^2*c)) := by
    apply (h.const_mul (b^2)).congr'
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [div_pow,Real.sq_sqrt hα.le]
    ring
  have hh := correlation_scale_finite (threshold_infty hb) ht
  have eq : √(b^2*c/2) = b*√(c/2) := by rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb.le]
  simpa only [eq,kernel] using hh

theorem gaussian_routing_infinite {δ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : ∀ᶠ α in 𝓝[>] (0:ℝ), δ α ∈ Icc 0 1)
    (h : Tendsto (fun α => δ α/α) (𝓝[>] 0) atTop) :
    Tendsto (fun α => rotatedRetention (b/√α) (√(δ α/(2-δ α)))) (𝓝[>] 0) (𝓝 0) := by
  apply correlation_scale_infinite (threshold_infty hb) hd
  apply (h.const_mul_atTop (sq_pos_of_pos hb)).congr'
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [div_pow,Real.sq_sqrt hα.le]
  ring

theorem rotated_zero (u : ℝ) : rotatedRetention u 0 = 1 := by
  simp [rotatedRetention,(tail_pos u).ne']
  change 2*upperTail 0 = 1
  rw [tail_zero]; norm_num

theorem rotated_unit {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) : rotatedRetention u r ∈ Icc (0:ℝ) 1 :=
  ⟨rotated_nonneg _ _,(rotated_antitone hu le_rfl hr).trans_eq (rotated_zero u)⟩

/-- The higher rival threshold has a vanishing fraction of the marginal tail. -/
theorem faster_tail {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    Tendsto (fun α : ℝ => upperTail (b/√α)/upperTail (a/√α)) (𝓝[>] 0) (𝓝 0) := by
  have ex := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))
  have hu := threshold_infty ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,hKpos⟩ := ((ex.eventually_lt_const hε).and (eventually_gt_atTop (0:ℝ))).exists
  have hov := normal_overshoot hu (tendsto_const_nhds (x := K))
  have hdiff : Tendsto (fun α : ℝ => (b-a)*a/α) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mul_pos (sub_pos.mpr hb) ha)
  filter_upwards [hov.eventually_lt_const hK,hdiff.eventually (eventually_gt_atTop K),self_mem_nhdsWithin] with α hsmall hlarge (hα : 0 < α)
  have hu0 : 0 < a/√α := by positivity
  have hge : a/√α+K/(a/√α) ≤ b/√α := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hu0]
    have hsq := Real.sq_sqrt hα.le
    have he : (b/√α-a/√α)*(a/√α) = (b-a)*a/α := by rw [← sub_div,div_mul_div_comm,← pow_two,hsq]
    rw [he]
    exact hlarge.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (tail_nonneg _) (tail_nonneg _))]
  exact (div_le_div_of_nonneg_right (tail_strictAnti.antitone hge) (tail_nonneg _)).trans_lt hsmall
end
end Cue.Routing
