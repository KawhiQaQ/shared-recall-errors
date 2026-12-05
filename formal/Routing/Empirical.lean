module
public import Routing.QuenchedLimit
@[expose] public section
open Finset Real Filter
namespace Cue.Routing
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Sampling fluctuations from independent output rows, conditional on an
arbitrary common input bank. The observable can differ in every row. -/
theorem empirical_conditional (S : Finset ι) (hs : S.Nonempty) (f : ι → Ω → ℝ)
    (bound : ∀ i ∈ S, ∀ w, |f i w| ≤ 1) :
    avg (fun w : ι → Ω => |(∑ i ∈ S, (f i (w i)-avg (f i)))/(S.card:ℝ)|) ≤ 1/√(S.card:ℝ) := by
  let g := fun i w => f i w-avg (f i)
  have hz (i) : avg (g i) = 0 := by simp only [g,avg_sub,avg_const,sub_self]
  have hv (i) (hi : i ∈ S) : avg (fun w => (g i w)^2) ≤ 1 := by
    rw [show (fun w => (g i w)^2) = (fun w => (f i w-avg (f i))^2) from rfl,centered_square_mean]
    have hb (w : Ω) : (f i w)^2 ≤ (1:ℝ) := by
      simpa using (sq_le_sq.mpr (show |f i w| ≤ |(1:ℝ)| by simpa using bound i hi w))
    have hh := avg_mono hb
    rw [avg_const] at hh
    nlinarith [sq_nonneg (avg (f i))]
  have h2 := coordinate_variance S g (fun i _ => hz i)
  have up : avg (fun w : ι → Ω => |∑ i ∈ S, g i (w i)|) ≤ √(S.card:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    apply (avg_abs_sq _).trans
    rw [h2]
    simpa using sum_le_sum hv
  have hcard : (0:ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  have he (w : ι → Ω) : |(∑ i ∈ S, (f i (w i)-avg (f i)))/(S.card:ℝ)| = (S.card:ℝ)⁻¹*|∑ i ∈ S,g i (w i)| := by
    rw [abs_div,abs_of_pos hcard,div_eq_inv_mul]
  simp_rw [he]
  rw [avg_mul]
  calc
    _ ≤ ((S.card:ℝ)⁻¹)*√(S.card:ℝ) := by gcongr
    _ = _ := by
      have hsqrt := Real.sq_sqrt hcard.le
      field_simp
      nlinarith

def complexAvg {A : Type*} [Fintype A] (f : A → ℂ) := (∑ w, f w)/(Fintype.card A:ℂ)

omit [Nonempty Ω] in
theorem complexAvg_re (f : Ω → ℂ) : (complexAvg f).re = avg (fun w => (f w).re) := by
  unfold complexAvg avg
  rw [show (Fintype.card Ω:ℂ) = ((Fintype.card Ω:ℝ):ℂ) by norm_cast,Complex.div_ofReal_re,Complex.re_sum]

omit [Nonempty Ω] in
theorem complexAvg_im (f : Ω → ℂ) : (complexAvg f).im = avg (fun w => (f w).im) := by
  unfold complexAvg avg
  rw [show (Fintype.card Ω:ℂ) = ((Fintype.card Ω:ℝ):ℂ) by norm_cast,Complex.div_ofReal_im,Complex.im_sum]

theorem empirical_complex (S : Finset ι) (hs : S.Nonempty) (f : ι → Ω → ℂ)
    (bound : ∀ i ∈ S, ∀ w, ‖f i w‖ ≤ 1) :
    avg (fun w : ι → Ω => ‖(∑ i ∈ S, (f i (w i)-complexAvg (f i)))/(S.card:ℂ)‖) ≤ 2/√(S.card:ℝ) := by
  let Z := fun (w : ι → Ω) => (∑ i ∈ S, (f i (w i)-complexAvg (f i)))/(S.card:ℂ)
  have chain := avg_mono (fun w => Complex.norm_le_abs_re_add_abs_im (Z w))
  rw [avg_add] at chain
  have er := empirical_conditional S hs (fun i w => (f i w).re)
    (fun i hi w => (Complex.abs_re_le_norm _).trans (bound i hi w))
  have ei := empirical_conditional S hs (fun i w => (f i w).im)
    (fun i hi w => (Complex.abs_im_le_norm _).trans (bound i hi w))
  have hcard : (S.card:ℂ) = ((S.card:ℝ):ℂ) := by norm_cast
  simp only [Z,hcard,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.re_sum,Complex.im_sum,
    Complex.sub_re,Complex.sub_im,complexAvg_re,complexAvg_im] at chain
  rw [hcard]
  exact chain.trans ((add_le_add er ei).trans_eq (by ring))
end
end Cue.Routing
