module
public import Routing.RowLaw
@[expose] public section
open Finset Real Complex
namespace Cue.Routing
noncomputable section
variable {n p : ℕ}

/-- Fourier transform of a single reference-gauged row at fixed Y. The signal
coefficient is the sum of the two Fourier arguments for equal-degree masks. -/
def rowTransform (k : Fin (p+2)) (Y : Patterns n p) (a : ℝ) (c : Fin n → ℝ) : ℂ :=
  let A := fun (m : Fin (p+2)) => if m=0 then a else linearSign c (columnGauge Y m)
  phase (A k)*∏ m ∈ univ.erase k, (Real.cos (A m):ℂ)

theorem transform_physical (k : Fin (p+2)) (Y : Patterns n p) (M N : Finset (Fin n)) (x y : ℝ) :
    (∑ row : Fin (p+2) → Bool, phase (∑ m, sign (row k)*sign (row m)*memoryField Y M N x y m)) /
        (Fintype.card (Fin (p+2) → Bool):ℂ) =
    rowTransform k Y (M.card*x+N.card*y) (inputWeights M N x y) := row_signed_char _ _

def noiseError (m : ℕ) (V : ℝ) := 6*m*V^2+√(3*m*V^2)/2

theorem target_transform_error (a : ℝ) (c : Fin n → ℝ) :
    let V := ∑ j, (c j)^2
    avg (fun Y : Patterns n p => ‖rowTransform 0 Y a c-phase a*(Real.exp (-((p+1:ℕ)*V)/2):ℝ)‖) ≤
      noiseError (p+1) V := by
  let S := (univ : Finset (Fin (p+2))).erase 0
  have hS : S.card = p+1 := by simp [S]
  have eq (Y : Patterns n p) : rowTransform 0 Y a c =
      phase a*(∏ m ∈ S, Real.cos (linearSign c (columnGauge Y m)):ℝ) := by
    unfold rowTransform
    simp only [Complex.ofReal_prod]
    congr 1
    apply prod_congr rfl
    intro m hm
    simp [(mem_erase.mp hm).1]
  simp_rw [eq,← mul_sub,norm_mul,phase_norm,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [hS,noiseError] using conditional_char_error S c

theorem rival_transform_error (a : ℝ) (c : Fin n → ℝ) :
    let V := ∑ j, (c j)^2
    avg (fun Y : Patterns n p => ‖rowTransform 1 Y a c-
      ((Real.cos a * Real.exp (-((p:ℝ)*V)/2):ℝ):ℂ)‖) ≤
      √V + noiseError p V := by
  let S := ((univ : Finset (Fin (p+2))).erase 1).erase 0
  have h10 : (1 : Fin (p+2)) ≠ 0 := by intro h; have hv := congrArg Fin.val h; simp at hv
  have h0 : (0:Fin (p+2)) ∈ (univ.erase 1 : Finset _) := mem_erase.mpr ⟨Ne.symm h10,mem_univ _⟩
  have hS : S.card = p := by simp [S,card_erase_of_mem h0]
  let V := ∑ j, (c j)^2
  let u := fun (Y : Patterns n p) m => linearSign c (columnGauge Y m)
  let z := fun Y => ∏ m ∈ S, Real.cos (u Y m)
  let v := Real.exp (-(p*V)/2)
  have eq (Y : Patterns n p) : rowTransform 1 Y a c = (Real.cos a:ℂ)*(phase (u Y 1)*(z Y:ℂ)) := by
    dsimp only [rowTransform]
    rw [← prod_erase_mul _ _ h0]
    simp only [h10,ite_false,ite_true,z,Complex.ofReal_prod]
    have eqP : (∏ m ∈ S,(Real.cos (if m=0 then a else linearSign c (columnGauge Y m)):ℂ)) =
        ∏ m ∈ S,(Real.cos (u Y m):ℂ) := by
      apply prod_congr rfl
      intro m hm
      simp [u,(mem_erase.mp hm).1]
    change _ * ((∏ m ∈ S, _) * _) = _
    rw [eqP]
    dsimp only [u]
    ring
  have err := conditional_char_error S c
  rw [hS] at err
  have vsmall : avg (fun Y => |u Y 1|) ≤ √V := by
    apply Real.le_sqrt_of_sq_le
    apply (avg_abs_sq _).trans_eq
    change avg ((fun (T : Fin (p+2) → Fin n → Bool) => (linearSign c (T 1))^2) ∘ columnGauge) = _
    rw [avg_equiv,avg_coordinate 1 (fun w => (linearSign c w)^2)]
    exact (projection_column_moments c).1
  have point (Y : Patterns n p) : ‖rowTransform 1 Y a c-((Real.cos a*v:ℝ):ℂ)‖ ≤
      |u Y 1|+|z Y-v| := by
    rw [eq,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have ha : |Real.cos a| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have hz : |z Y| ≤ 1 := by
      rw [show |z Y| = ∏ m ∈ S, |Real.cos (u Y m)| by simp [z, Finset.abs_prod]]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
    calc
      _ ≤ 1*‖phase (u Y 1)*(z Y:ℂ)-(v:ℂ)‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = ‖(phase (u Y 1)-1)*(z Y:ℂ)+((z Y:ℂ)-(v:ℂ))‖ := by rw [one_mul]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,Complex.norm_real,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
        exact add_le_add (by simpa only [mul_one] using mul_le_mul (phase_displacement _) hz (abs_nonneg _) (abs_nonneg _)) le_rfl
  have h := avg_mono point
  rw [avg_add] at h
  exact h.trans (add_le_add vsmall err)
end
end Cue.Routing
