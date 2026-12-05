module
public import Routing.ConditionalField
@[expose] public section
open Real Finset Filter
open scoped Topology
namespace Cue.Routing
noncomputable section
theorem input_variance {n : ℕ} (M N : Finset (Fin n)) (x y : ℝ) :
    ∑ j, (inputWeights M N x y j)^2 = M.card*x^2+N.card*y^2+2*(M ∩ N).card*x*y := by
  have eq (j : Fin n) : (inputWeights M N x y j)^2 =
      (if j ∈ M then x^2 else 0)+(if j ∈ N then y^2 else 0)+(if j ∈ M∩N then 2*x*y else 0) := by
    by_cases h : j ∈ M <;> by_cases k : j ∈ N <;> simp [inputWeights,masked,h,k]; ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib]
  rw [← sum_filter,← sum_filter,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem noiseError_vanish {ι : Type*} {l : Filter ι} {m : ι → ℕ} {V : ι → ℝ} {v : ℝ}
    (hv : Tendsto V l (𝓝 0)) (h : Tendsto (fun j => (m j:ℝ)*V j) l (𝓝 v)) :
    Tendsto (fun j => noiseError (m j) (V j)) l (𝓝 0) := by
  have hzero : Tendsto (fun j => m j*V j^2) l (𝓝 0) := by
    simpa [pow_two,mul_assoc] using h.mul hv
  have hh := (hzero.const_mul 6).add (((hzero.const_mul 3).sqrt).div_const 2)
  simpa [noiseError,mul_assoc] using hh

theorem avg_limit_of_error {ι : Type*} {l : Filter ι} {FType : ι → Type*} [∀ j, Fintype (FType j)] [∀ j, Nonempty (FType j)]
      (F : (j : ι) → FType j → ℂ) (m : ι → ℂ) (M : ℂ) (hM : Tendsto m l (𝓝 M))
      {e : ι → ℝ} (he : Tendsto e l (𝓝 0)) (bound : ∀ j, avg (fun w => ‖F j w-m j‖) ≤ e j) :
      Tendsto (fun j => avg (fun w => ‖F j w-M‖)) l (𝓝 0) := by
    have hz := tendsto_iff_norm_sub_tendsto_zero.mp hM
    have hu : Tendsto (fun j => e j+‖m j-M‖) l (𝓝 0) := by simpa using he.add hz
    apply squeeze_zero (fun j => avg_nonneg (fun _ => norm_nonneg _)) _ hu
    intro j
    have hm := avg_mono (fun (w : FType j) => (show ‖F j w-M‖ ≤ ‖F j w-m j‖+‖m j-M‖ by simpa only [dist_eq_norm] using dist_triangle (F j w) (m j) M))
    rw [avg_add,avg_const] at hm
    exact hm.trans (add_le_add (bound j) le_rfl)

/-- Averaged distance from a deterministic limiting characteristic function.
This is a conditional row law, with no assumption on the layouts at other rows. -/
theorem quenched_projection_limit {ι : Type*} {l : Filter ι}
    (n p d : ι → ℕ) (M N : (j : ι) → Finset (Fin (n j)))
    (hM : ∀ j, (M j).card = d j) (hN : ∀ j, (N j).card = d j) {α ρ : ℝ}
    (hd : Tendsto (fun j => (d j:ℝ)) l atTop)
    (hα : Tendsto (fun j => ((p j+1:ℕ):ℝ)/(d j:ℝ)) l (𝓝 α))
    (hρ : Tendsto (fun j => (((M j ∩ N j).card):ℝ)/(d j:ℝ)) l (𝓝 ρ)) (x y : ℝ) :
    let c := fun j => inputWeights (M j) (N j) (x/d j) (y/d j)
    let v := α*(x^2+y^2+2*ρ*x*y)
    (Tendsto (fun j => avg (fun Y : Patterns (n j) (p j) =>
      ‖rowTransform 0 Y (x+y) (c j)-phase (x+y)*(Real.exp (-v/2):ℝ)‖)) l (𝓝 0)) ∧
    (Tendsto (fun j => avg (fun Y : Patterns (n j) (p j) =>
      ‖rowTransform 1 Y (x+y) (c j)-((Real.cos (x+y)*Real.exp (-v/2):ℝ):ℂ)‖)) l (𝓝 0)) := by
  let c := fun j => inputWeights (M j) (N j) (x/d j) (y/d j)
  let v := α*(x^2+y^2+2*ρ*x*y)
  let V := fun j => ∑ i, (c j i)^2
  let B := fun j => x^2+y^2+2*((((M j) ∩ (N j)).card:ℝ)/d j)*x*y
  have hB : Tendsto B l (𝓝 (x^2+y^2+2*ρ*x*y)) :=
    (((hρ.const_mul 2).mul_const x).mul_const y).const_add _
  have hpos := hd.eventually (eventually_gt_atTop (0:ℝ))
  have eq : ∀ᶠ j in l, V j=B j/d j := by
    filter_upwards [hpos] with j hj
    dsimp [V,c,B]
    rw [input_variance,hM,hN]
    field_simp
  have hv0 : Tendsto V l (𝓝 0) := by
    have hh := hB.mul hd.inv_tendsto_atTop
    apply (show Tendsto (fun j => B j/d j) l (𝓝 0) by simpa [div_eq_mul_inv] using hh).congr' (eq.mono fun _ heq => heq.symm)
  have ht : Tendsto (fun j => ((p j+1:ℕ):ℝ)*V j) l (𝓝 v) := by
    refine (hα.mul hB).congr' ?_
    filter_upwards [eq] with j hj
    rw [hj]
    ring
  have hr : Tendsto (fun j => (p j:ℝ)*V j) l (𝓝 v) := by
    have hh := ht.sub hv0
    simpa [add_mul] using hh
  constructor
  · apply avg_limit_of_error (F := fun j (Y : Patterns (n j) (p j)) => rowTransform 0 Y (x+y) (c j)) (e := fun j => noiseError (p j+1) (V j)) (m := fun j => phase (x+y)*((Real.exp (-(((p j+1:ℕ):ℝ)*V j)/2):ℝ):ℂ))
    · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp (ht.neg.div_const 2))).const_mul _
    · exact noiseError_vanish hv0 ht
    · intro j
      exact target_transform_error _ _
  · apply avg_limit_of_error (F := fun j (Y : Patterns (n j) (p j)) => rowTransform 1 Y (x+y) (c j)) (e := fun j => √(V j)+noiseError (p j) (V j)) (m := fun j => ((Real.cos (x+y)*Real.exp (-((p j:ℝ)*V j)/2):ℝ):ℂ))
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((Real.continuous_exp.continuousAt.tendsto.comp (hr.neg.div_const 2)).const_mul _)
    · simpa using hv0.sqrt.add (noiseError_vanish hv0 hr)
    · intro j
      exact rival_transform_error _ _
end
end Cue.Routing
