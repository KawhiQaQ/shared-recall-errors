module
public import Routing.SpectralMGF
public import Routing.FiniteLaw
@[expose] public section
open Finset Filter Set MeasureTheory Real
open scoped Topology
namespace Cue.Routing
noncomputable section

def rowPower {n P : ℕ} (F : Finset (Fin n)) (X : Fin n → Fin P → Bool) (v : Fin P → ℝ) :=
  ∑ j ∈ F, (linearSign v (X j))^2

/-- Finite Chernoff estimate with the exact leading Gaussian constant. No
restriction on the number of columns is built into this inequality. -/
theorem bank_tail {n P : ℕ} (F : Finset (Fin n)) (v : Fin P → ℝ)
    (hv : ∑ i, (v i)^2 ≤ 1) {s : ℝ} (hs : 0 < s) (hs1 : s < 1/2) (a : ℝ) :
    (uniformLaw (Fin n → Fin P → Bool)).real {X | a ≤ rowPower F X v} ≤
      (1/√(1-2*s))^F.card / exp (s*a) := by
  let f := fun (j : Fin n) (w : Fin P → Bool) => if j ∈ F then exp (s*(linearSign v w)^2) else 1
  let E := fun X => exp (s*rowPower F X v)
  have factor (X : Fin n → Fin P → Bool) : E X = ∏ j, f j (X j) := by
    dsimp [E,rowPower,f]
    rw [mul_sum,Real.exp_sum]
    simp
  have mom : (∫ X, E X ∂uniformLaw _) ≤ (1/√(1-2*s))^F.card := by
    rw [uniform_integral,smul_eq_mul]
    rw [mul_comm,← div_eq_mul_inv]
    simp_rw [factor]
    rw [cube_product]
    have point (j : Fin n) : ((∑ w, f j w)/(Fintype.card (Fin P → Bool):ℝ)) ≤
        if j ∈ F then 1/√(1-2*s) else 1 := by
      by_cases hj : j ∈ F
      · simpa [f,hj] using sign_square_mgf v hv hs.le hs1
      · simp [f,hj]
    calc
      _ ≤ ∏ j : Fin n, (if j ∈ F then 1/√(1-2*s) else 1) := by
        gcongr with j hj
        exact point j
      _ = _ := by simp
  have markov := mul_meas_ge_le_integral_of_nonneg (μ := uniformLaw (Fin n → Fin P → Bool))
    (f := E) (.of_forall fun _ => (Real.exp_pos _).le) (Integrable.of_finite) (exp (s*a))
  have same : {X | exp (s*a) ≤ E X} = {X | a ≤ rowPower F X v} := by
    ext X
    change exp _ ≤ exp _ ↔ _
    rw [exp_le_exp,mul_le_mul_iff_right₀ hs]
    rfl
  rw [same] at markov
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact markov.trans mom)

theorem grid_tail {n P K : ℕ} (F : Finset (Fin n)) {s : ℝ} (hs : 0 < s) (hs1 : s < 1/2) (a : ℝ) :
    (uniformLaw (Fin n → Fin P → Bool)).real
      {X | ∃ g : Grid P K, (∑ i, (gridVector g i)^2) ≤ 1 ∧ a ≤ rowPower F X (gridVector g)} ≤
      (2:ℝ)^((K+2)*P) * ((1/√(1-2*s))^F.card/exp (s*a)) := by
  classical
  let event := fun (g : Grid P K) => {X : Fin n → Fin P → Bool |
    (∑ i, (gridVector g i)^2) ≤ 1 ∧ a ≤ rowPower F X (gridVector g)}
  have eq : {X | ∃ g : Grid P K, (∑ i, (gridVector g i)^2) ≤ 1 ∧ a ≤ rowPower F X (gridVector g)} =
      ⋃ g ∈ (univ : Finset (Grid P K)), event g := by ext; simp [event]
  rw [eq]
  apply (measureReal_biUnion_finset_le univ event).trans
  have ub (g : Grid P K) : (uniformLaw _).real (event g) ≤ (1/√(1-2*s))^F.card/exp (s*a) := by
    by_cases h : (∑ i, (gridVector g i)^2) ≤ 1
    · simpa [event,h] using bank_tail F (gridVector g) h hs hs1 a
    · simp [event,h]
      positivity
  calc
    _ ≤ ∑ _g : Grid P K, (1/√(1-2*s))^F.card/exp (s*a) := sum_le_sum fun g _ => ub g
    _ = (Fintype.card (Grid P K):ℝ) * ((1/√(1-2*s))^F.card/exp (s*a)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast grid_card P K) (by positivity)
end
end Cue.Routing
