module
public import Routing.Net
public import Routing.GaussianPair
@[expose] public section
namespace Cue.Routing
open Finset Real Set MeasureTheory ProbabilityTheory
noncomputable section
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- Factorization over rows or columns of the actual finite uniform sign bank. -/
theorem cube_product (f : ι → β → ℝ) [Nonempty β] :
    (∑ s : ι → β, ∏ i, f i (s i)) / (Fintype.card (ι → β):ℝ) =
    ∏ i, ((∑ b, f i b)/(Fintype.card β:ℝ)) := by
  classical
  have h := prod_univ_sum (fun _ : ι => (univ : Finset β)) f
  simp only [Fintype.piFinset_univ] at h
  rw [← h,prod_div_distrib]
  simp

def linearSign (v : ι → ℝ) (s : ι → Bool) := ∑ i, v i*sign (s i)

theorem sign_mgf (v : ι → ℝ) (t : ℝ) :
    (∑ s, exp (t*linearSign v s)) / (Fintype.card (ι → Bool):ℝ) ≤ exp (t^2*(∑ i, (v i)^2)/2) := by
  have he (s : ι → Bool) : exp (t*linearSign v s) = ∏ i, exp (t*(v i*sign (s i))) := by
    rw [linearSign,mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [cube_product (fun i b => exp (t*(v i*sign b)))]
  have one (i : ι) : ((∑ b : Bool, exp (t*(v i*sign b)))/(Fintype.card Bool:ℝ)) = cosh (t*v i) := by
    simp [sign,Real.cosh_eq]
  simp_rw [one]
  calc
    _ ≤ ∏ i, exp ((t*v i)^2/2) := by
      gcongr
      exact cosh_le_exp_half_sq _
    _ = _ := by rw [← Real.exp_sum]; congr 1; simp only [mul_pow]; rw [← sum_div,← mul_sum]

/-- Square exponential moment of a standard normal below its singularity. -/
theorem normal_square_mgf {s : ℝ} (hs : s < 1/2) :
    (∫ z : ℝ, exp (s*z^2) ∂normal) = 1/√(1-2*s) := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1:NNReal) ≠ 0)]
  have eq (z : ℝ) : density z • exp (s*z^2) = (√(2*π))⁻¹ * exp (-(1/2-s)*z^2) := by
    rw [density_formula,smul_eq_mul,mul_assoc,← Real.exp_add]
    congr 2
    ring
  change (∫ z : ℝ, density z • exp (s*z^2)) = _
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num)]
  have hd : 0 < 1/2-s := by linarith
  have he : √(1-2*s) = √2*√(1/2-s) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  rw [he]
  field_simp

theorem normal_square_integrable {s : ℝ} (hs : s < 1/2) :
    Integrable (fun z : ℝ => exp (s*z^2)) normal := by
  apply Integrable.of_integral_ne_zero
  rw [normal_square_mgf hs]
  have h : 0 < 1-2*s := by linarith
  positivity

/-- Gaussian linearization of the square and the exact finite Rademacher MGF
bound give a dimension-free upper bound with unit leading variance. -/
theorem sign_square_mgf (v : ι → ℝ) (hv : ∑ i, (v i)^2 ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1/2) :
    (∑ w, exp (s*(linearSign v w)^2))/(Fintype.card (ι → Bool):ℝ) ≤ 1/√(1-2*s) := by
  let T := √(2*s)
  have hT : T^2 = 2*s := Real.sq_sqrt (by positivity)
  have identity (w : ι → Bool) :
      exp (s*(linearSign v w)^2) = ∫ z : ℝ, exp ((T*z)*(linearSign v w)) ∂normal := by
    have eq (z : ℝ) : (T*z)*(linearSign v w) = (T*linearSign v w)*z := by ring
    simp_rw [eq]
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (T*linearSign v w)
    change (∫ z : ℝ, exp ((T*linearSign v w)*z) ∂normal) = _ at h
    rw [h]
    simp only [zero_mul,zero_add,NNReal.coe_one,one_mul,mul_pow,hT]
    apply congrArg Real.exp
    ring
  have int (w : ι → Bool) : Integrable (fun z : ℝ => exp ((T*z)*linearSign v w)) normal := by
    simpa only [mul_right_comm T] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (T*linearSign v w))
  simp_rw [identity]
  rw [← integral_finsetSum _ (fun w _ => int w),← integral_div,← normal_square_mgf hs1]
  apply integral_mono ((integrable_finsetSum univ (fun w _ => int w)).div_const _) (normal_square_integrable hs1)
  intro z
  apply (sign_mgf v (T*z)).trans
  apply Real.exp_le_exp.mpr
  rw [mul_pow,hT]
  nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg hs (sq_nonneg z))]

end
end Cue.Routing
