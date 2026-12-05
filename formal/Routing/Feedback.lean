module
public import Routing.Restricted
public import Routing.Dynamics
@[expose] public section
namespace Cue.Routing
open Finset Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {n p : ℕ}
abbrev vec {k : ℕ} (u : Fin k → ℝ) : Space k := WithLp.toLp 2 u

theorem bank_coordinate {P : ℕ} (X : Fin n → Fin P → Bool) (F : Finset (Fin n))
    (x : Space P) (j : Fin n) :
    bankMap X F x j = if j ∈ F then ∑ m, sign (X j m)*x m else 0 := by
  change (∑ m, (if j ∈ F then sign (X j m) else 0)*x m) = _
  by_cases hj : j ∈ F <;> simp [hj]

theorem bank_column {P : ℕ} (X : Fin n → Fin P → Bool) (F : Finset (Fin n)) (m : Fin P) (j : Fin n) :
    bankMap X F (EuclideanSpace.single m 1) j = if j ∈ F then sign (X j m) else 0 := by
  rw [bank_coordinate]
  simp [PiLp.single_apply,mul_ite]

theorem adjoint_coordinate {P : ℕ} (X : Fin n → Fin P → Bool) (F : Finset (Fin n))
    (x : Space n) (m : Fin P) :
    (bankMap X F).adjoint x m = ∑ j ∈ F, sign (X j m)*x j := by
  have h := (bankMap X F).adjoint_inner_right (EuclideanSpace.single m 1) x
  simp only [EuclideanSpace.inner_single_left,map_one,one_mul] at h
  rw [h,PiLp.inner_apply]
  simp [bank_column,ite_mul,mul_comm]

theorem feedback_operator (w : Disorder n p) (u : Fin n → ℝ) :
    vec (Cue.applyK (feedback w) u) =
      (n:ℝ)⁻¹ • bankMap w.1 univ ((bankMap w.1 univ).adjoint (vec u)) := by
  ext i
  change ∑ j, ((∑ m, sign (w.1 i m)*sign (w.1 j m))/(n:ℝ))*u j = (n:ℝ)⁻¹ * _
  change _ = (n:ℝ)⁻¹ * (bankMap w.1 univ ((bankMap w.1 univ).adjoint (vec u))) i
  rw [bank_coordinate]
  simp only [mem_univ,ite_true,adjoint_coordinate]
  change _ = (n:ℝ)⁻¹ * ∑ m, sign (w.1 i m)*(∑ j, sign (w.1 j m)*u j)
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro j _
  ring

theorem support_adjoint (w : Disorder n p) (F : Finset (Fin n)) (u : Fin n → ℝ) (h : ∀ j ∉ F, u j=0) :
    (bankMap w.1 univ).adjoint (vec u) = (bankMap w.1 F).adjoint (vec u) := by
  ext m
  rw [adjoint_coordinate,adjoint_coordinate]
  apply sum_subset_zero_on_sdiff (by simp) _ (fun _ _ => rfl) |>.symm
  intro j hj
  simp [h j (mem_sdiff.mp hj).2]

theorem response_energy (w : Disorder n p) (u : Fin n → ℝ) :
    Cue.pair u (Cue.applyK (feedback w) u) = (n:ℝ)⁻¹ * ‖(bankMap w.1 univ).adjoint (vec u)‖^2 := by
  have hi (x y : Fin n → ℝ) : Cue.pair x y = inner ℝ (vec x) (vec y) := by simp [Cue.pair,PiLp.inner_apply,mul_comm,vec]
  rw [hi,feedback_operator,real_inner_smul_right]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem restricted_energy (w : Disorder n p) (F : Finset (Fin n)) (u : Fin n → ℝ) (h : ∀ j ∉ F, u j=0) :
    Cue.pair u (Cue.applyK (feedback w) u) ≤ (n:ℝ)⁻¹*‖bankMap w.1 F‖^2*‖vec u‖^2 := by
  rw [response_energy,support_adjoint w F u h,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa using (bankMap w.1 F).adjoint.le_opNorm (vec u)

theorem restricted_response (w : Disorder n p) (F : Finset (Fin n)) (u : Fin n → ℝ) (h : ∀ j ∉ F, u j=0) :
    ‖vec (Cue.applyK (feedback w) u)‖ ≤ (n:ℝ)⁻¹*‖bankMap w.1 univ‖*‖bankMap w.1 F‖*‖vec u‖ := by
  rw [feedback_operator,support_adjoint w F u h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  calc
    _ ≤ (n:ℝ)⁻¹*(‖bankMap w.1 univ‖*(‖bankMap w.1 F‖*‖vec u‖)) := by
      gcongr
      exact ((bankMap w.1 univ).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (by simpa using (bankMap w.1 F).adjoint.le_opNorm (vec u)) (norm_nonneg _))
    _ = _ := by ring

def stored (w : Disorder n p) (k : Fin (p+2)) := fun i => w.1 i k

theorem stored_norm_sq (w : Disorder n p) (k : Fin (p+2)) :
    ‖vec (values (stored w k))‖^2 = (n:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ i, (sign (w.1 i k))^2 = _
  simp [pow_two,sign_sq]

theorem reference_residual (w : Disorder n p) (k : Fin (p+2)) (hn : 0 < n) {η : ℝ}
    (upper : ‖bankMap w.1 univ‖^2 ≤ (1+η)*n) :
    ‖vec (residual (stored w k) w)‖^2 ≤ n*(1+η)*η := by
  let A := bankMap w.1 univ
  let z := vec (values (stored w k))
  let e : Space (p+2) := EuclideanSpace.single k 1
  have hz : ‖z‖^2 = n := stored_norm_sq w k
  have he : ‖e‖ = 1 := by simp [e]
  have hAe : A e = z := by ext j; simp [A,e,bank_column,z,values,stored]
  have adj : ‖A.adjoint z‖^2 ≤ (1+η)*(n:ℝ)^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.adjoint.le_opNorm z) 2
    simp only [mul_pow,LinearIsometryEquiv.norm_map,hz] at h
    nlinarith [mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  let v := A.adjoint z - (n:ℝ) • e
  have hv : ‖v‖^2 ≤ η*(n:ℝ)^2 := by
    have hdot : inner ℝ (A.adjoint z) e = (n:ℝ) := by
      rw [ContinuousLinearMap.adjoint_inner_left,hAe,real_inner_self_eq_norm_sq,hz]
    dsimp only [v]
    rw [norm_sub_sq_real,real_inner_smul_right,hdot,norm_smul,he, mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : vec (residual (stored w k) w) = (n:ℝ)⁻¹ • A v := by
    change vec (Cue.applyK (feedback w) (values (stored w k))) - z = _
    rw [feedback_operator]
    dsimp only [v]
    rw [map_sub,map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hnr,one_smul,hAe]
  rw [eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hA := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
  rw [mul_pow] at hA
  have hb := hA.trans (mul_le_mul upper hv (sq_nonneg _) (by nlinarith [sq_nonneg ‖A‖]))
  calc
    _ ≤ ((n:ℝ)⁻¹)^2 * (((1+η)*n)*(η*(n:ℝ)^2)) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by field_simp
end
end Cue.Routing
