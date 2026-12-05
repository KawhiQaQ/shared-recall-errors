module
public import Routing.Extreme
@[expose] public section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Cue.Routing
noncomputable section
variable {ι : Type*} {l : Filter ι}

/-- r ≥ 0, so increasing r raises both terms of the one-dimensional threshold. -/
private theorem integrand_le {u r t : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    density t * (upperTail (u*√(1+r^2)+r*t)/upperTail u) ≤ density t := by
  apply mul_le_of_le_one_right (density_strict_pos _).le
  apply (div_le_one (tail_pos _)).mpr
  apply tail_strictAnti.antitone
  have h : 1 ≤ √(1+r^2) := by simpa using sqrt_le_sqrt (show 1 ≤ 1+r^2 by nlinarith [sq_nonneg r])
  nlinarith [mul_nonneg hr ht]

theorem rotated_nonneg (u r : ℝ) : 0 ≤ rotatedRetention u r := by
  unfold rotatedRetention
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro t
  exact mul_nonneg (density_strict_pos _).le (div_nonneg (tail_nonneg _) (tail_nonneg _))

theorem rotated_antitone {u r s : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (hrs : r ≤ s) :
    rotatedRetention u s ≤ rotatedRetention u r := by
  let f := fun (v t : ℝ) => density t * (upperTail (u*√(1+v^2)+v*t)/upperTail u)
  have int (v : ℝ) (hv : 0 ≤ v) : IntegrableOn (f v) (Ioi 0) := by
    have cont : Continuous upperTail := continuous_iff_continuousAt.mpr fun x => (tail_derivative x).continuousAt
    apply (integrable_gaussianPDFReal 0 1).integrableOn.mono' (g := density)
    · exact (density_cont.mul ((cont.comp (by fun_prop : Continuous (fun t : ℝ => u*√(1+v^2)+v*t))).div_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change |density t * (_ / _)| ≤ _
      rw [abs_of_nonneg (mul_nonneg (density_strict_pos _).le (div_nonneg (tail_nonneg _) (tail_nonneg _)))]
      exact integrand_le hu hv (le_of_lt ht)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono_ae (int s (hr.trans hrs)) (int r hr)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  apply mul_le_mul_of_nonneg_left _ (density_strict_pos t).le
  apply div_le_div_of_nonneg_right _ (tail_nonneg _)
  apply tail_strictAnti.antitone
  have hs : √(1+r^2) ≤ √(1+s^2) := sqrt_le_sqrt (by gcongr)
  exact add_le_add (mul_le_mul_of_nonneg_left hs hu) (mul_le_mul_of_nonneg_right hrs (le_of_lt ht))

theorem rotated_limit_infty [l.IsCountablyGenerated] {u r : ι → ℝ}
    (hu : Tendsto u l atTop) (ha : Tendsto (fun i => u i*r i) l atTop) :
    Tendsto (fun i => rotatedRetention (u i) (r i)) l (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => 2*upperTail t) atTop (𝓝 0) := by
    have h : Tendsto upperTail atTop (𝓝 0) := tendsto_integral_Ioi_zero (f := density) (μ := volume) tendsto_id
    simpa using h.const_mul 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hsmall,hK⟩ := ((hz.eventually_lt_const hε).and (eventually_gt_atTop (0:ℝ))).exists
  have hu0 := hu.eventually (eventually_gt_atTop (0:ℝ))
  have hc : Tendsto (fun i => u i*(K/u i)) l (𝓝 K) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu0] with i hi
    field_simp
  have hlim := rotated_limit hu (hu0.mono fun i hi => div_nonneg hK.le hi.le) hc
  filter_upwards [hlim.eventually_lt_const hsmall,ha.eventually (eventually_ge_atTop K),hu0] with i hi hi' hp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rotated_nonneg _ _)]
  exact (rotated_antitone hp.le (div_nonneg hK.le hp.le)
    ((div_le_iff₀ hp).mpr (by simpa [mul_comm] using hi'))).trans_lt hi

theorem correlation_scale_finite [l.IsCountablyGenerated] {u δ : ι → ℝ} {τ : ℝ}
    (hu : Tendsto u l atTop)
    (ht : Tendsto (fun i => (u i)^2*δ i) l (𝓝 τ)) :
    Tendsto (fun i => rotatedRetention (u i) (√(δ i/(2-δ i)))) l (𝓝 (2*upperTail (√(τ/2)))) := by
  have hu0 := hu.eventually (eventually_gt_atTop (0:ℝ))
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hu
  have hd0 : Tendsto δ l (𝓝 0) := by
    have h : Tendsto (fun i => (u i)^2*δ i*((u i)⁻¹)^2) l (𝓝 0) := by simpa using ht.mul (hi.pow 2)
    apply h.congr'
    filter_upwards [hu0] with i hi'
    field_simp
  have hden : Tendsto (fun i => 2-δ i) l (𝓝 2) := by simpa using hd0.const_sub 2
  apply rotated_limit hu (.of_forall fun i => sqrt_nonneg _)
  have h := (ht.div hden (by norm_num)).sqrt
  refine h.congr' ?_
  filter_upwards [hu0] with i hip
  change √((u i)^2*δ i/(2-δ i)) = _
  rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hip.le]

theorem correlation_scale_infinite [l.IsCountablyGenerated] {u δ : ι → ℝ}
    (hu : Tendsto u l atTop) (hd : ∀ᶠ i in l, δ i ∈ Icc (0:ℝ) 1)
    (ht : Tendsto (fun i => (u i)^2*δ i) l atTop) :
    Tendsto (fun i => rotatedRetention (u i) (√(δ i/(2-δ i)))) l (𝓝 0) := by
  apply rotated_limit_infty hu
  have h := tendsto_sqrt_atTop.comp (ht.atTop_div_const (by norm_num : 0 < (2:ℝ)))
  apply tendsto_atTop_mono' l _ h
  filter_upwards [hd,hu.eventually (eventually_gt_atTop (0:ℝ))] with i hdi hui
  change √((u i)^2*δ i/2) ≤ _
  rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hui.le]
  apply mul_le_mul_of_nonneg_left _ hui.le
  apply sqrt_le_sqrt
  exact div_le_div_of_nonneg_left hdi.1 (by linarith [hdi.2]) (by linarith [hdi.1])

end
end Cue.Routing
