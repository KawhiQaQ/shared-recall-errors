module
public import Routing.CueMoments
@[expose] public section
open Real Finset Filter
open scoped Topology
namespace Cue.Routing
noncomputable section

/-- Termwise error when a sign is replaced by a Gaussian of equal variance. -/
theorem cos_gaussian (x : ℝ) (hx : |x| ≤ 1) : |cos x-exp (-(x^2)/2)| ≤ x^4 := by
  have h2 : x^2 ≤ 1 := by nlinarith [sq_abs x, sq_nonneg (1-|x|), mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1+|x| by positivity)]
  have hs : |-(x^2)/2| ≤ 1 := by rw [abs_of_nonpos (by nlinarith [sq_nonneg x] : -(x^2)/2 ≤ 0)]; linarith
  obtain ⟨ha,hb⟩ := abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)
  obtain ⟨hc,hd⟩ := abs_le.mp (Real.cos_bound hx)
  rw [show |x|^4 = x^4 by rcases abs_cases x with h|h <;> rw [h.1]; ring] at hc hd
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x^2)],by nlinarith [sq_nonneg (x^2)]⟩

theorem cos_product_gaussian {β : Type*} (S : Finset β) (c : β → ℝ) (hc : ∀ a ∈ S, |c a| ≤ 1) :
    |(∏ a ∈ S, cos (c a))-exp (-(∑ a ∈ S, (c a)^2)/2)| ≤ ∑ a ∈ S, (c a)^4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    let v := ∑ b ∈ A, (c b)^2
    let z := ∏ b ∈ A, cos (c b)
    let w := exp (-v/2)
    have h1 : |cos (c a)| ≤ 1 := abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
    have hw : |w| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by have hv : 0 ≤ v := Finset.sum_nonneg (fun _ _ => sq_nonneg _); linarith)
    have hdiff : |z-w| ≤ ∑ b ∈ A, (c b)^4 := ih (fun b hb => hc b (mem_insert_of_mem hb))
    rw [prod_insert ha,sum_insert ha,sum_insert ha]
    rw [show -( (c a)^2 + ∑ b ∈ A, (c b)^2)/2 = -(c a)^2/2 + -v/2 by dsimp [v]; ring,exp_add]
    change |cos (c a)*z-exp (-(c a)^2/2)*w| ≤ _
    calc
      _ = |cos (c a)*(z-w)+(cos (c a)-exp (-(c a)^2/2))*w| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1*(∑ b ∈ A, (c b)^4)+(c a)^4*1 := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul h1 hdiff (abs_nonneg _) zero_le_one)
          (mul_le_mul (cos_gaussian _ (hc _ (mem_insert_self _ _))) hw (abs_nonneg _) (by positivity))
      _ = _ := by ring

/-- Convergence for a triangular Rademacher array with arbitrary deterministic
weights. The local fourth-power sum controls the full projection error. -/
theorem product_clt {ι : Type*} {l : Filter ι} {B : ι → Type*} (S : (i : ι) → Finset (B i))
    (c : (i : ι) → B i → ℝ) {V : ℝ} (hc : ∀ᶠ i in l, ∀ a ∈ S i, |c i a| ≤ 1)
    (hv : Tendsto (fun i => ∑ a ∈ S i, (c i a)^2) l (𝓝 V))
    (hk : Tendsto (fun i => ∑ a ∈ S i, (c i a)^4) l (𝓝 0)) :
    Tendsto (fun i => ∏ a ∈ S i, cos (c i a)) l (𝓝 (exp (-V/2))) := by
  let E := fun i => exp (-(∑ a ∈ S i, (c i a)^2)/2)
  let C := fun i => ∏ a ∈ S i, cos (c i a)
  have he : Tendsto E l (𝓝 (exp (-V/2))) := continuous_exp.continuousAt.tendsto.comp (hv.neg.div_const 2)
  have herr : Tendsto (fun i => C i-E i) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (.of_forall fun i => abs_nonneg _) (hc.mono fun i hi => cos_product_gaussian _ _ hi) hk
  simpa [C,E] using herr.add he

end
end Cue.Routing
