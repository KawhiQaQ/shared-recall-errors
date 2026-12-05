module
public import Routing.SelfAverage
@[expose] public section
open Finset Complex
namespace Cue.Routing
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n p : ℕ}

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*(x:ℂ))

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by simp [phase,mul_add,Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

theorem phase_displacement (x : ℝ) : ‖phase x-1‖ ≤ |x| := by
  have h := (lipschitzWith_circleMap 0 1).dist_le_mul x 0
  simpa [phase,circleMap,dist_eq_norm,mul_comm,Real.norm_eq_abs] using h

def gaugeRow (k : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun w m := if m=k ∨ w k = true then w m else !(w m)
  invFun w m := if m=k ∨ w k = true then w m else !(w m)
  left_inv := by intro w; funext m; by_cases hm : m=k <;> cases h : w k <;> simp [hm,h]
  right_inv := by intro w; funext m; by_cases hm : m=k <;> cases h : w k <;> simp [hm,h]

theorem row_signed_char (k : ι) (a : ι → ℝ) :
    (∑ w : ι → Bool, phase (∑ m, sign (w k)*sign (w m)*a m))/(Fintype.card (ι → Bool):ℂ) =
    phase (a k)*∏ m ∈ univ.erase k, (Real.cos (a m):ℂ) := by
  let S := univ.erase k
  let f := fun m (b : Bool) => if m=k then (1:ℂ) else phase (sign b*a m)
  let prodF := fun w : ι → Bool => ∏ m, f m (w m)
  have eq (w : ι → Bool) : phase (∑ m, sign (w k)*sign (w m)*a m) = phase (a k)*prodF (gaugeRow k w) := by
    rw [← sum_erase_add _ _ (mem_univ k),sign_sq,one_mul,add_comm,phase_add]
    congr 1
    unfold prodF
    rw [← prod_erase_mul _ _ (mem_univ k)]
    simp only [f,ite_eq_left rfl,mul_one]
    simp only [phase,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
    apply prod_congr rfl
    intro m hm
    have hmk := (mem_erase.mp hm).1
    cases hk : w k <;> cases hj : w m <;> simp [gaugeRow,hmk,hk,hj,sign]
  simp_rw [eq]
  rw [← mul_sum,mul_div_assoc]
  congr 1
  rw [(gaugeRow k).sum_comp prodF]
  have h := prod_univ_sum (fun _ : ι => (univ : Finset Bool)) f
  simp only [Fintype.piFinset_univ] at h
  change (∑ w : ι → Bool, ∏ m, f m (w m))/_ = _
  rw [← h]
  have hey : (Fintype.card (ι → Bool):ℂ) = ∏ _ : ι, (2:ℂ) := by simp
  rw [hey,← prod_div_distrib]
  have term (m : ι) : (∑ b, f m b)/2 = if m=k then 1 else (Real.cos (a m):ℂ) := by
    by_cases hm : m=k
    · simp [f,hm]
    · simp [f,hm,phase,sign,Complex.cos,mul_comm]
  simp_rw [term]
  rw [← prod_erase_mul _ _ (mem_univ k)]
  simp only [ite_true,mul_one]
  apply prod_congr rfl
  intro m hm
  exact ite_eq_right (mem_erase.mp hm).1


def inputWeights (M N : Finset (Fin n)) (x y : ℝ) (j : Fin n) :=
  masked M x j+masked N y j

def memoryField (Y : Patterns n p) (M N : Finset (Fin n)) (x y : ℝ) (m : Fin (p+2)) :=
  if m=0 then M.card*x+N.card*y else linearSign (inputWeights M N x y) (columnGauge Y m)

theorem input_sum (Y : Patterns n p) (M N : Finset (Fin n)) (x y : ℝ) (m : Fin (p+2)) :
    memoryField Y M N x y m =
      x*(∑ j ∈ M,sign (Y j 0)*sign (Y j m))+y*(∑ j ∈ N,sign (Y j 0)*sign (Y j m)) := by
  by_cases h : m=0
  · subst m; simp [memoryField,sign_sq,mul_comm]
  · simp only [memoryField,ite_eq_right h,linearSign,inputWeights,add_mul,sum_add_distrib]
    simp_rw [columnGauge_bit Y h]
    simp [masked,bit,ite_mul,mul_sum]

/-- Exact finite link from both physical clamped fields to the reference-gauged
row characteristic function; both layouts use the very same input bank. -/
theorem project_fields (w : Disorder n p) (k : Fin (p+2)) (S T : Mask n) (i : Fin n) (x y : ℝ) :
    sign (w.1 i k)*(x*field w S i+y*field w T i) =
      ∑ m, sign (w.1 i k)*sign (w.1 i m)*
        memoryField w.2 (S i) (T i) (x/(S i).card) (y/(T i).card) m := by
  simp_rw [input_sum]
  unfold field
  simp only [div_eq_mul_inv,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro m _ <;> apply sum_congr rfl <;> intro j _ <;> ring
end
end Cue.Routing
