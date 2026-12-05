module
public import Routing.RowPair
@[expose] public section
open Filter Finset Real
open scoped Topology
namespace Cue.Routing
noncomputable section

/-- One-row bivariate Gaussian projection at fixed load. The conditional input-bank
average is uniform in the choice of the output signs and in both deterministic menus. -/
theorem clamped_projection_limit {ι : Type*} {l : Filter ι}
    (n p d : ι → ℕ) (i : (j : ι) → Fin (n j)) (X : (j : ι) → Patterns (n j) (p j))
    (M N : (j : ι) → Finset (Fin (n j))) (hM : ∀ j, (M j).card = d j)
    (hN : ∀ j, (N j).card = d j) {α ρ : ℝ}
    (hd : Tendsto (fun j => (d j:ℝ)) l atTop)
    (hα : Tendsto (fun j => ((p j+1:ℕ):ℝ)/(d j:ℝ)) l (𝓝 α))
    (hρ : Tendsto (fun j => (((M j ∩ N j).card):ℝ)/(d j:ℝ)) l (𝓝 ρ)) (x y : ℝ) :
    Tendsto (fun j => (∑ Y : Patterns (n j) (p j), Complex.exp (Complex.I*
      (x/(d j)*rawNoise (X j) (i j) (M j) Y+y/(d j)*rawNoise (X j) (i j) (N j) Y:ℝ))) /
      (Fintype.card (Patterns (n j) (p j)):ℂ)) l
      (𝓝 ((exp (-(α*(x^2+y^2+2*ρ*x*y))/2):ℝ):ℂ)) := by
  let S := fun j => support (p := p j) (M j) ∪ support (N j)
  let c := fun j => rowWeight (X j) (i j) (M j) (N j) (x/d j) (y/d j)
  let V := α*(x^2+y^2+2*ρ*x*y)
  let B := fun j => (|x|+|y|)/(d j:ℝ)
  have hpos := hd.eventually (eventually_gt_atTop (0:ℝ))
  have hB : Tendsto B l (𝓝 0) := by simpa [B,div_eq_mul_inv] using hd.inv_tendsto_atTop.const_mul (|x|+|y|)
  have hb (j a) : |c j a| ≤ B j := by
    have h := row_weight_bound (X j) (i j) (M j) (N j) (x/d j) (y/d j) a
    simpa [B,c,abs_div,abs_of_nonneg (show (0:ℝ) ≤ d j by positivity),add_div] using h
  have hv : Tendsto (fun j => ∑ a ∈ S j, (c j a)^2) l (𝓝 V) := by
    have hh := hα.mul (((hρ.const_mul 2).mul_const x |>.mul_const y).const_add (x^2+y^2))
    refine hh.congr' ?_
    filter_upwards [hpos] with j hj
    dsimp [S,c]
    rw [row_variance,hM,hN]
    field_simp
  have hk : Tendsto (fun j => ∑ a ∈ S j, (c j a)^4) l (𝓝 0) := by
    have hu : Tendsto (fun j => (B j)^2*(∑ a ∈ S j,(c j a)^2)) l (𝓝 0) := by simpa using (hB.pow 2).mul hv
    apply squeeze_zero (fun _ => sum_nonneg (fun _ _ => by positivity)) _ hu
    intro j
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    have hs : (c j a)^2 ≤ (B j)^2 := sq_le_sq.mpr ((hb j a).trans (le_abs_self _))
    calc
      _ = (c j a)^2*(c j a)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hsmall := (hB.eventually_lt_const zero_lt_one).mono fun j hj a (_ : a ∈ S j) => (hb j a).trans hj.le
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (product_clt S c hsmall hv hk))
  refine h.congr' (.of_forall fun j => ?_)
  simpa only [Function.comp_apply,Complex.ofReal_prod,S,c] using (row_pair_char (X j) (i j) (M j) (N j) (x/d j) (y/d j)).symm

end
end Cue.Routing
