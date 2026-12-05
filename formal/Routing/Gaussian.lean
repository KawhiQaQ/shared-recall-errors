module
public import Mathlib

@[expose] public section
open Real Set MeasureTheory ProbabilityTheory Finset Filter
namespace Cue.Routing
noncomputable section

abbrev density : ℝ → ℝ := gaussianPDFReal 0 1
def upperTail (x : ℝ) : ℝ := ∫ t in Ioi x, density t
def kernel (b c : ℝ) : ℝ := 2 * upperTail (b * √(c / 2))

theorem density_cont : Continuous density := by
  unfold density gaussianPDFReal
  fun_prop

theorem density_strict_pos (x : ℝ) : 0 < density x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem tail_derivative (x : ℝ) : HasDerivAt upperTail (-density x) x := by
  have eq : upperTail = fun y => upperTail 0 - ∫ t in (0:ℝ)..y, density t := by
    funext y
    have h := intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := y)
      (integrable_gaussianPDFReal 0 1).integrableOn (integrable_gaussianPDFReal 0 1).integrableOn
    unfold upperTail
    linarith
  rw [eq]
  have h := intervalIntegral.integral_hasDerivAt_right (density_cont.intervalIntegrable 0 x)
    density_cont.stronglyMeasurable.stronglyMeasurableAtFilter density_cont.continuousAt
  simpa using h.const_sub (upperTail 0)

theorem density_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : density y ≤ density x := by
  simp only [density,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  gcongr

private theorem kernel_eq (b : ℝ) : kernel b = fun c => 2 * upperTail ((b / √2) * √c) := by
  funext c
  simp only [kernel, Real.sqrt_div' c (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

theorem kernel_strictConvex (b : ℝ) (hb : 0 < b) : StrictConvexOn ℝ (Ici 0) (kernel b) := by
  rw [kernel_eq]
  let B := b / √2
  have hB : 0 < B := by dsimp [B]; positivity
  have cont : Continuous upperTail := continuous_iff_continuousAt.mpr fun x =>
    (tail_derivative x).continuousAt
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici _)
  · fun_prop
  rw [interior_Ici]
  have deriv' (x : ℝ) (hx : 0 < x) :
      deriv (fun c => 2 * upperTail (B * √c)) x = -(B * density (B * √x) / √x) := by
    have h := ((tail_derivative (B * √x)).comp x
      ((Real.hasDerivAt_sqrt hx.ne').const_mul B)).const_mul 2
    change deriv (fun c => 2 * upperTail (B * √c)) x = _
    convert h.deriv using 1 <;> try rfl
    field_simp
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change deriv (fun c => 2 * upperTail (B * √c)) x < deriv (fun c => 2 * upperTail (B * √c)) y
  rw [deriv' x hx,deriv' y hy,neg_lt_neg_iff]
  have hs : √x < √y := Real.sqrt_lt_sqrt hx.le hxy
  have hm := density_anti (mul_nonneg hB.le (Real.sqrt_nonneg x)) (mul_le_mul_of_nonneg_left hs.le hB.le)
  calc
    _ ≤ B * density (B * √x) / √y := by gcongr
    _ < _ := div_lt_div_of_pos_left (mul_pos hB (density_strict_pos _)) (Real.sqrt_pos.2 hx) hs

/-- Optimal allocation for the actual Gaussian kernel, including the boundary c=0. -/
theorem allocation {ι : Type*} [Fintype ι] (b : ℝ) (hb : 0 < b) (w c : ι → ℝ)
    (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hc : ∀ i, 0 ≤ c i) :
    kernel b (∑ i, w i * c i) ≤ ∑ i, w i * kernel b (c i) ∧
    (kernel b (∑ i, w i * c i) = ∑ i, w i * kernel b (c i) ↔ ∀ i j, c i = c j) := by
  classical
  have h := kernel_strictConvex b hb
  constructor
  · simpa using h.convexOn.map_sum_le (t := univ) (w := w) (p := c)
      (fun i _ => (hw i).le) h1 (fun i _ => hc i)
  · simpa using h.map_sum_eq_iff_of_pos (t := univ) (w := w) (p := c)
      (fun i _ => hw i) h1 (fun i _ => hc i)

end
end Cue.Routing
