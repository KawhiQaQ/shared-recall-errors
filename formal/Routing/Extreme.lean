module
public import Routing.Mills
@[expose] public section
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace Cue.Routing
noncomputable section
variable {ι : Type*} {l : Filter ι}

/-- A displacement a/u at a diverging threshold has relative Gaussian tail exp(-a). -/
theorem normal_overshoot {u A : ι → ℝ} {a : ℝ} (hu : Tendsto u l atTop)
    (hA : Tendsto A l (𝓝 a)) :
    Tendsto (fun i => upperTail (u i + A i/u i) / upperTail (u i)) l (𝓝 (exp (-a))) := by
  let e := fun i => A i/u i
  let v := fun i => u i + e i
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hu
  have he : Tendsto e l (𝓝 0) := by simpa [e,div_eq_mul_inv] using hA.mul hi
  have hv : Tendsto v l atTop := hu.atTop_add he
  have hpos := hu.eventually (eventually_gt_atTop (0:ℝ))
  have hvpos := hv.eventually (eventually_gt_atTop (0:ℝ))
  have hpow : Tendsto (fun i => -(A i) - (e i)^2/2) l (𝓝 (-a)) := by
    simpa using hA.neg.sub ((he.pow 2).div_const 2)
  have hcorr : Tendsto (fun i => (1+e i/u i)⁻¹) l (𝓝 1) := by
    simpa [div_eq_mul_inv] using ((he.mul hi).const_add 1).inv₀ (by norm_num)
  have hM := (mills_ratio.comp hv).div (mills_ratio.comp hu) (by norm_num)
  have h := (hM.mul (continuous_exp.continuousAt.tendsto.comp hpow)).mul hcorr
  have hp : Tendsto (fun i => ((upperTail (v i)/(density (v i)/v i)) /
      (upperTail (u i)/(density (u i)/u i))) * exp (-A i - (e i)^2/2) *
      (1+e i/u i)⁻¹) l (𝓝 (exp (-a))) := by simpa [Function.comp_def] using h
  refine hp.congr' ?_
  filter_upwards [hpos,hvpos] with i hui hvi
  have heq : exp (-A i - (e i)^2/2) = density (v i) / density (u i) := by
    rw [density_formula, density_formula, mul_div_mul_left _ _ (by positivity : (√(2*π))⁻¹ ≠ 0),
        ← Real.exp_sub]
    congr 1
    have hmul : e i * u i = A i := div_mul_cancel₀ _ hui.ne'
    dsimp [v]
    nlinarith
  rw [heq]
  have hratio : 1+e i/u i = v i/u i := by dsimp [v]; field_simp
  rw [hratio]
  change _ = upperTail (v i)/upperTail (u i)
  field_simp [(tail_pos _).ne', (density_strict_pos _).ne', hui.ne', hvi.ne']

/-- Rotation into the independent sum and difference coordinates of a
standard Gaussian pair. The parameter r is sqrt((1-rho)/(1+rho)). -/
def rotatedRetention (u r : ℝ) : ℝ :=
  2 * ∫ t in Ioi (0:ℝ), density t * (upperTail (u*√(1+r^2)+r*t)/upperTail u)

private theorem shifted_density_integral (a : ℝ) :
    (∫ t in Ioi (0:ℝ), density t * exp (-(a^2/2+a*t))) = upperTail a := by
  have hshift (t : ℝ) : density t * exp (-(a^2/2+a*t)) = density (t+a) := by
    rw [density_formula, density_formula, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hshift]
  have h := (Homeomorph.addRight a).measurableEmbedding.setIntegral_map
    (μ := volume) density (Ioi a)
  change (∫ t in Ioi a, density t ∂Measure.map (fun x : ℝ => x+a) volume) = _ at h
  rw [map_add_right_eq_self] at h
  have hpre : (fun t : ℝ => t+a) ⁻¹' Ioi a = Ioi 0 := by
    ext x
    simp
  change _ = ∫ t in (fun t : ℝ => t+a) ⁻¹' Ioi a, density (t+a) at h
  rw [hpre] at h
  exact h.symm

/-- Hüsler--Reiss limit in the rotated coordinates, including zero perturbation. -/
theorem rotated_limit [l.IsCountablyGenerated] {u r : ι → ℝ} {a : ℝ}
    (hu : Tendsto u l atTop) (hr : ∀ᶠ i in l, 0 ≤ r i)
    (ha : Tendsto (fun i => u i*r i) l (𝓝 a)) :
    Tendsto (fun i => rotatedRetention (u i) (r i)) l (𝓝 (2*upperTail a)) := by
  have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hu
  have hpos := hu.eventually (eventually_gt_atTop (0:ℝ))
  have hr0 : Tendsto r l (𝓝 0) := by
    have h : Tendsto (fun i => u i*r i*(u i)⁻¹) l (𝓝 0) := by simpa using ha.mul hi
    refine h.congr' ?_
    filter_upwards [hpos] with i hui
    field_simp
  have hs : Tendsto (fun i => √(1+(r i)^2)+1) l (𝓝 2) := by
    convert (((hr0.pow 2).const_add 1).sqrt.add_const 1) using 1; norm_num
  have tailcont : Continuous upperTail := continuous_iff_continuousAt.mpr
    (fun x => (tail_derivative x).continuousAt)
  let F := fun i t => density t * (upperTail (u i*√(1+(r i)^2)+r i*t)/upperTail (u i))
  have hlim : Tendsto (fun i => ∫ t in Ioi (0:ℝ), F i t) l
      (𝓝 (∫ t in Ioi (0:ℝ), density t * exp (-(a^2/2+a*t)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := density)
    · apply Eventually.of_forall
      intro i
      apply Continuous.aestronglyMeasurable
      dsimp [F]
      apply density_cont.mul
      apply Continuous.div_const
      apply tailcont.comp
      fun_prop
    · filter_upwards [hr,hpos] with i hri hui
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hh : 1 ≤ √(1+(r i)^2) := by
        simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+(r i)^2 by nlinarith [sq_nonneg (r i)])
      have hge : u i ≤ u i*√(1+(r i)^2)+r i*t := by nlinarith [mul_nonneg hri ht0.le]
      have hle := tail_strictAnti.antitone hge
      dsimp [F]
      rw [abs_of_nonneg (mul_nonneg (density_strict_pos _).le (div_nonneg (tail_nonneg _) (tail_nonneg _)))]
      apply mul_le_of_le_one_right (density_strict_pos t).le
      exact (div_le_one (tail_pos _)).mpr hle
    · exact (integrable_gaussianPDFReal 0 1).integrableOn
    · apply Eventually.of_forall
      intro t
      let A := fun i => (u i*r i)^2/(√(1+(r i)^2)+1)+u i*r i*t
      have hA : Tendsto A l (𝓝 (a^2/2+a*t)) := ((ha.pow 2).div hs (by norm_num)).add (ha.mul_const t)
      have h := (normal_overshoot hu hA).const_mul (density t)
      refine h.congr' ?_
      filter_upwards [hpos] with i hui
      have he : u i+A i/u i = u i*√(1+(r i)^2)+r i*t := by
        dsimp [A]
        have hn : √(1+(r i)^2)+1 ≠ 0 := by positivity
        have hsq := Real.sq_sqrt (show 0 ≤ 1+(r i)^2 by positivity)
        field_simp [hn,hui.ne']
        nlinarith [congrArg (fun x : ℝ => (u i)^2*x) hsq]
      simp only [he,F]
  rw [shifted_density_integral] at hlim
  exact hlim.const_mul 2

end
end Cue.Routing
