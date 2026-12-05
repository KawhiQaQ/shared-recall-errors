module
public import Routing.InputColumns
@[expose] public section
namespace Cue.Routing
open Finset Real
noncomputable section

theorem avg_abs_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (avg (fun w => |f w|))^2 ≤ avg (fun w => (f w)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Ω => (1:ℝ)) (fun w => |f w|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at h
  have hc : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold avg
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
  convert h using 1
  field_simp

theorem global_cos_gaussian (x : ℝ) : |cos x-exp (-(x^2)/2)| ≤ 2*x^4 := by
  by_cases hx : |x| ≤ 1
  · exact (cos_gaussian x hx).trans (by nlinarith [sq_nonneg (x^2)])
  have hs := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg x)).mpr (lt_of_not_ge hx)
  rw [sq_abs] at hs
  have h4 := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg x)).mpr (by nlinarith : 1 < x^2)
  have he : exp (-(x^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact abs_le.mpr ⟨by nlinarith [neg_one_le_cos x],by nlinarith [cos_le_one x,exp_pos (-(x^2)/2)]⟩

theorem all_product_error {ι : Type*} (S : Finset ι) (c : ι → ℝ) :
    |(∏ i ∈ S, cos (c i))-exp (-(∑ i ∈ S, (c i)^2)/2)| ≤ 2*∑ i ∈ S, (c i)^4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let a := cos (c i)
    let b := exp (-(c i)^2/2)
    let V := ∑ j ∈ S,(c j)^2
    let v := exp (-V/2)
    let u := ∏ j ∈ S, cos (c j)
    have hv : |v| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_one_iff.mpr
      have hV : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have ha : |a| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have h := global_cos_gaussian (c i)
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    rw [show -((c i)^2+∑ j ∈ S,(c j)^2)/2 = -(c i)^2/2+-V/2 by dsimp [V]; ring,exp_add]
    change |a*u-b*v| ≤ _
    calc
      _ = |a*(u-v)+(a-b)*v| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1*(2*∑ j ∈ S,(c j)^4)+(2*(c i)^4)*1 := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul ha ih (abs_nonneg _) zero_le_one)
          (mul_le_mul h hv (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x/2)-exp (-y/2)| ≤ |x-y|/2 := by
  have one (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : exp (-a/2)-exp (-b/2) ≤ (b-a)/2 := by
    have h := Real.add_one_le_exp ((a-b)/2)
    have hp : exp (-a/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have he : exp (-b/2) = exp (-a/2)*exp ((a-b)/2) := by rw [← exp_add]; congr 1; ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (-a/2)).le,
      mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hab)]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    linarith [one x y hx h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (by linarith)))]
    linarith [one y x hy h]

/-- A quantitative conditional characteristic-function estimate averaged over
the input bank. All output rows may read the very same input lines. -/
theorem conditional_char_error {n p : ℕ} (S : Finset (Fin (p+2))) (c : Fin n → ℝ) :
    let V := ∑ j, (c j)^2
    let U := fun (Y : Patterns n p) m => linearSign c (columnGauge Y m)
    avg (fun Y => |(∏ m ∈ S, cos (U Y m))-exp (-(S.card*V)/2)|) ≤
      6*S.card*V^2 + √(3*S.card*V^2)/2 := by
  let V := ∑ j, (c j)^2
  let Ω := Fin n → Bool
  let U := fun (w : Ω) => linearSign c w
  let W := fun (Y : Fin (p+2) → Ω) => ∑ m ∈ S, (U (Y m))^2
  have Vnn : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have V2 : avg (fun w => (U w)^2) = V := (projection_column_moments c).1
  have V4 : avg (fun w => (U w)^4) ≤ 3*V^2 := (projection_column_moments c).2
  have hcenter : avg (fun w => (U w)^2-V) = 0 := by rw [avg_sub,avg_const,V2,sub_self]
  have hv : avg (fun w => ((U w)^2-V)^2) ≤ 3*V^2 := by
    conv_lhs => rw [← V2,centered_square_mean]
    simp only [← pow_mul] at *
    nlinarith [sq_nonneg (avg (fun w => (U w)^2))]
  have hvar : avg (fun Y => (W Y-S.card*V)^2) ≤ S.card*(3*V^2) := by
    have eq (Y : Fin (p+2) → Ω) : W Y-S.card*V = ∑ m ∈ S, ((U (Y m))^2-V) := by simp [W,sum_sub_distrib]
    simp_rw [eq]
    rw [coordinate_variance S (fun _ w => (U w)^2-V) (fun _ _ => hcenter)]
    simpa using mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg S.card)
  have hdev : avg (fun Y => |W Y-S.card*V|) ≤ √(3*S.card*V^2) := by
    apply Real.le_sqrt_of_sq_le
    exact (avg_abs_sq _).trans (hvar.trans_eq (by ring))
  have hsum : avg (fun (Y : Fin (p+2) → Ω) => ∑ m ∈ S, (U (Y m))^4) ≤ S.card*(3*V^2) := by
    rw [avg_sum]
    simp_rw [avg_coordinate (f := fun w => (U w)^4)]
    simpa using mul_le_mul_of_nonneg_left V4 (Nat.cast_nonneg S.card)
  let diff := fun (Y : Fin (p+2) → Ω) => |(∏ m ∈ S, cos (U (Y m)))-exp (-(S.card*V)/2)|
  change avg (diff ∘ columnGauge) ≤ _
  rw [avg_equiv]
  have hpoint (Y : Fin (p+2) → Ω) : diff Y ≤
      2*(∑ m ∈ S, (U (Y m))^4)+(1/2)*|W Y-S.card*V| := by
    apply (abs_sub_le _ (exp (-(W Y)/2)) _).trans
    apply add_le_add (all_product_error S (fun m => U (Y m))) _
    have h := exp_neg_lipschitz (sum_nonneg (fun m (_ : m ∈ S) => sq_nonneg (U (Y m)))) (mul_nonneg (Nat.cast_nonneg S.card) Vnn)
    simpa only [W,one_div,div_eq_inv_mul,mul_one] using h
  have hh := avg_mono hpoint
  rw [avg_add,avg_mul,avg_mul] at hh
  change avg diff ≤ 6*S.card*V^2+√(3*S.card*V^2)/2
  linarith
end
end Cue.Routing
