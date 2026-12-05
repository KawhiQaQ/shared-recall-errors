module
public import Routing.FiniteLaw
public import Routing.SpectralMGF
@[expose] public section
open Finset Real MeasureTheory
namespace Cue.Routing
noncomputable section
variable {Ω β : Type*} [Fintype Ω]

def avg (f : Ω → ℝ) := (∑ w, f w)/(Fintype.card Ω:ℝ)

theorem avg_eq_integral [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (f : Ω → ℝ) :
    avg f = ∫ w, f w ∂uniformLaw Ω := by rw [uniform_integral,smul_eq_mul,mul_comm,← div_eq_mul_inv]; rfl

theorem avg_const [Nonempty Ω] (x : ℝ) : avg (fun _ : Ω => x) = x := by simp [avg,Fintype.card_ne_zero]

theorem avg_add (f g : Ω → ℝ) : avg (fun w => f w+g w) = avg f+avg g := by simp only [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : Ω → ℝ) : avg (fun w => f w-g w) = avg f-avg g := by simp only [avg,sum_sub_distrib,sub_div]

theorem avg_mul (x : ℝ) (f : Ω → ℝ) : avg (fun w => x*f w) = x*avg f := by unfold avg; rw [← mul_sum,mul_div_assoc]

theorem avg_sum (S : Finset β) (f : β → Ω → ℝ) : avg (fun w => ∑ a ∈ S, f a w) = ∑ a ∈ S, avg (f a) := by
  unfold avg
  rw [sum_comm,sum_div]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum (fun w _ => h w)

theorem avg_equiv {Γ : Type*} [Fintype Γ] (e : Ω ≃ Γ) (f : Γ → ℝ) : avg (f ∘ e) = avg f := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact e.sum_comp _

theorem avg_nonneg [Nonempty Ω] {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg f := by
  simpa only [avg_const] using avg_mono (f := fun _ => 0) h

theorem avg_markov [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {f : Ω → ℝ}
    (h : ∀ w, 0 ≤ f w) {t : ℝ} (ht : 0 < t) :
    (uniformLaw Ω).real {w | t ≤ f w} ≤ avg f/t := by
  rw [avg_eq_integral]
  exact (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact mul_meas_ge_le_integral_of_nonneg (.of_forall h) Integrable.of_finite _)

theorem avg_coordinate [Nonempty Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (f : Ω → ℝ) :
    avg (fun w : ι → Ω => f (w i)) = avg f := by
  let F := fun j (b : Ω) => if i=j then f b else 1
  have h := cube_product F
  change avg (fun w : ι → Ω => ∏ j, F j (w j)) = ∏ j, avg (F j) at h
  have left (w : ι → Ω) : (∏ j, F j (w j)) = f (w i) := by simp [F]
  have right (j : ι) : avg (F j) = if i=j then avg f else 1 := by
    by_cases he : i=j <;> simp [F,he,avg_const]
  simpa only [left,right,prod_ite_eq,mem_univ,ite_true] using h

theorem avg_two_coordinates [Nonempty Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (f g : Ω → ℝ) : avg (fun w : ι → Ω => f (w i)*g (w j)) = avg f*avg g := by
  let F := fun k (b : Ω) => (if i=k then f b else 1)*(if j=k then g b else 1)
  have h := cube_product F
  change avg (fun w : ι → Ω => ∏ k, F k (w k)) = ∏ k, avg (F k) at h
  have left (w : ι → Ω) : (∏ k, F k (w k)) = f (w i)*g (w j) := by unfold F; rw [prod_mul_distrib]; simp
  have right (k : ι) : avg (F k) = (if i=k then avg f else 1)*(if j=k then avg g else 1) := by
    by_cases hi : i=k <;> by_cases hj : j=k <;> simp_all [F,avg_const]
  simp_rw [left,right] at h
  rw [prod_mul_distrib] at h
  simpa only [prod_ite_eq,mem_univ,ite_true] using h

/-- Variance of a sum over independent coordinates of the uniform product. -/
theorem coordinate_variance [Nonempty Ω] {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (f : ι → Ω → ℝ) (hz : ∀ i ∈ S, avg (f i) = 0) :
    avg (fun w : ι → Ω => (∑ i ∈ S, f i (w i))^2) = ∑ i ∈ S, avg (fun b => (f i b)^2) := by
  have expand (w : ι → Ω) : (∑ i ∈ S, f i (w i))^2 = ∑ i ∈ S, ∑ j ∈ S, f i (w i)*f j (w j) := by
    rw [pow_two,sum_mul_sum]
  simp_rw [expand]
  rw [avg_sum]
  apply sum_congr rfl
  intro i hi
  rw [avg_sum,sum_eq_single_of_mem i hi]
  · simpa only [← pow_two] using avg_coordinate i (fun b => (f i b)^2)
  · intro j hj hji
    rw [avg_two_coordinates (Ne.symm hji),hz i hi,zero_mul]

end
end Cue.Routing
