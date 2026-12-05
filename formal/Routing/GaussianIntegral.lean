module
public import Routing.Truncation
@[expose] public section
namespace Cue.Routing
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section

/-- The exponential-overshoot representation of the overlap kernel in Eq. (11). -/
theorem overshoot_integral {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi (0:ℝ), exp (-x)*upperTail (a-x/(2*a))) = 2*upperTail a := by
  let k := (2*a)⁻¹
  let F := fun x : ℝ => -(exp (-x)*upperTail (a-x*k))-upperTail (a+x*k)
  have hk : 0<k := by dsimp [k]; positivity
  have shift (x : ℝ) : density (a+x*k) = exp (-x)*density (a-x*k) := by
    rw [density_formula,density_formula,mul_left_comm,← exp_add]
    congr 2
    dsimp [k]; field_simp; ring
  have deriv (x : ℝ) : HasDerivAt F (exp (-x)*upperTail (a-x*k)) x := by
    have minus := (hasDerivAt_id x).mul_const k |>.const_sub a
    have plus := (hasDerivAt_id x).mul_const k |>.const_add a
    have left := (tail_derivative (a-x*k)).comp x minus
    have right := (tail_derivative (a+x*k)).comp x plus
    have E := (hasDerivAt_id x).neg.exp
    have hh := (E.mul left).neg.sub right
    convert hh using 1
    · rfl
    · dsimp [id_eq]
      rw [shift]; ring
  have upper (u : ℝ) : upperTail u ≤ 1 := by
    calc
      _ ≤ ∫ t, density t := integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => (density_strict_pos _).le) (integrable_gaussianPDFReal 0 1)
      _ = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have exp0 : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have left : Tendsto (fun x : ℝ => exp (-x)*upperTail (a-x*k)) atTop (𝓝 0) :=
    squeeze_zero (fun x => mul_nonneg (exp_pos _).le (tail_nonneg _)) (fun x => mul_le_of_le_one_right (exp_pos _).le (upper _)) exp0
  have qt : Tendsto upperTail atTop (𝓝 0) := tendsto_integral_Ioi_zero (f := density) (μ := volume) tendsto_id
  have arg : Tendsto (fun x : ℝ => a+x*k) atTop atTop := tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hk)
  have ft : Tendsto F atTop (𝓝 0) := by simpa only [F,Function.comp_def,neg_zero,sub_zero] using left.neg.sub (qt.comp arg)
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0:ℝ)) (fun x _ => deriv x)
    (fun x _ => mul_nonneg (exp_pos _).le (tail_nonneg _)) ft
  change (∫ x in Ioi (0:ℝ), exp (-x)*upperTail (a-x*k)) = _
  simpa only [F,zero_mul,sub_zero,add_zero,neg_zero,exp_zero,one_mul,zero_sub,neg_sub,neg_neg,sub_neg_eq_add,two_mul] using hh

theorem hr_integral {τ : ℝ} (ht : 0<τ) :
    (∫ x in Ioi (0:ℝ), exp (-x)*upperTail ((τ-x)/√(2*τ))) = 2*upperTail (√(τ/2)) := by
  let a := √(τ/2)
  have ha : 0<a := sqrt_pos_of_pos (by positivity)
  have eq : √(2*τ) = 2*a := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,show a^2=τ/2 from sq_sqrt (by positivity)]
    ring
  have id (x : ℝ) : (τ-x)/√(2*τ)=a-x/(2*a) := by
    rw [eq,sub_div]
    congr 1
    apply (div_eq_iff (by positivity)).mpr
    nlinarith only [show a^2=τ/2 from sq_sqrt (by positivity)]
  simp_rw [id]
  exact overshoot_integral ha
end
end Cue.Routing
