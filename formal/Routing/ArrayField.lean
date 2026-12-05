module
public import Routing.EmpiricalTransfer
@[expose] public section
open Finset Real Filter
open scoped Topology
namespace Cue.Routing
noncomputable section

def referenceColumn (p : ℕ) : Family → Fin (p+2)
  | .fromRival => 1
  | _ => 0

def limitingPhase (f : Family) (sum variance : ℝ) : ℂ :=
  match f with
  | .fromRival => ((Real.cos sum*Real.exp (-variance/2):ℝ):ℂ)
  | _ => phase sum*(Real.exp (-variance/2):ℝ)

def sitePair {n p} (f : Family) (w : Disorder n p) (S T : Mask n) (i : Fin n) : ℝ×ℝ :=
  (sign (reference f w i)*field w S i,sign (reference f w i)*field w T i)

def empiricalPhase {n p} (f : Family) (w : Disorder n p) (S T : Mask n) (C : Finset (Fin n)) (x y : ℝ) :=
  (∑ i ∈ C, phase (x*(sitePair f w S T i).1+y*(sitePair f w S T i).2))/(C.card:ℂ)

/-- Empirical characteristic function of a common-overlap class, in L¹ over
the two physical pattern banks. Masks and the class are fixed before the draw. -/
theorem array_field_char (f : Family) (p d : ℕ → ℕ) (S T : (n : ℕ) → Mask n) (C : (n : ℕ) → Finset (Fin n))
    (hS : ∀ n i, ((S n) i).card = d n) (hT : ∀ n i, ((T n) i).card = d n)
    (o : ℕ → ℕ) (hoverlap : ∀ n, ∀ i ∈ C n, (((S n) i) ∩ ((T n) i)).card = o n) {α ρ : ℝ}
    (hd : Tendsto (fun n => (d n:ℝ)) atTop atTop) (hα : Tendsto (fun n => ((p n+1:ℕ):ℝ)/d n) atTop (𝓝 α))
    (hρ : Tendsto (fun n => (o n:ℝ)/d n) atTop (𝓝 ρ))
    (hC : Tendsto (fun n => ((C n).card:ℝ)) atTop atTop) (x y : ℝ) :
    Tendsto (fun n => avg (fun w : Disorder n (p n) => ‖empiricalPhase f w (S n) (T n) (C n) x y-
      limitingPhase f (x+y) (α*(x^2+y^2+2*ρ*x*y))‖)) atTop (𝓝 0) := by
  let L := limitingPhase f (x+y) (α*(x^2+y^2+2*ρ*x*y))
  let coeff := fun n i => inputWeights ((S n) i) ((T n) i) (x/d n) (y/d n)
  let k := fun n => referenceColumn (p n) f
  let err := fun n i => avg (fun Y : Patterns n (p n) => ‖rowTransform (k n) Y (x+y) (coeff n i)-L‖)
  have cn : ∀ᶠ n in atTop, (C n).Nonempty := (hC.eventually (eventually_gt_atTop (0:ℝ))).mono
    (fun n h => card_pos.mp (by exact_mod_cast h))
  have meanlim : Tendsto (fun n => (∑ i ∈ C n, err n i)/(C n).card) atTop (𝓝 0) := by
    apply average_limit_by_selection _ _ (fun n i => avg_nonneg (fun _ => norm_nonneg _)) cn
    intro m I hm hin
    have oh : Tendsto (fun j => ((((S (m j)) (I j)) ∩ ((T (m j)) (I j))).card:ℝ)/d (m j)) atTop (𝓝 ρ) := by
      refine (hρ.comp hm).congr' (.of_forall fun j => ?_)
      simp only [Function.comp_apply,hoverlap _ _ (hin j)]
    have pair := quenched_projection_limit m (p ∘ m) (d ∘ m) (fun j => S (m j) (I j))
      (fun j => T (m j) (I j)) (fun j => hS _ _) (fun j => hT _ _) (hd.comp hm) (hα.comp hm) oh x y
    cases f with
    | ground | allStable => exact pair.1
    | fromRival => exact pair.2
  have sampling : Tendsto (fun n => 2/√((C n).card:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_sqrt_atTop.comp hC).inv_tendsto_atTop.const_mul 2
  have upper := sampling.add meanlim
  rw [add_zero] at upper
  apply squeeze_zero' (.of_forall fun n => avg_nonneg (fun _ => norm_nonneg _)) _ upper
  filter_upwards [cn,hd.eventually (eventually_gt_atTop (0:ℝ))] with n hcn hdn
  let h := fun (i : Fin n) (Y : Patterns n (p n)) (w : Fin (p n+2) → Bool) =>
    phase (∑ m, sign (w (k n))*sign (w m)*memoryField Y (S n i) (T n i) (x/d n) (y/d n) m)
  have ub := empirical_transfer (C n) hcn h L (fun _ _ _ _ => (phase_norm _).le)
  have means (i : Fin n) (Y : Patterns n (p n)) : complexAvg (h i Y) = rowTransform (k n) Y (x+y) (coeff n i) := by
    have he := transform_physical (k n) Y (S n i) (T n i) (x/d n) (y/d n)
    rw [hS,hT,show (d n:ℝ)*(x/d n)+(d n:ℝ)*(y/d n)=x+y by field_simp] at he
    exact he
  have phys (w : Disorder n (p n)) (i : Fin n) :
      phase (x*(sitePair f w (S n) (T n) i).1+y*(sitePair f w (S n) (T n) i).2)=h i w.2 (w.1 i) := by
    have hr : reference f w i = w.1 i (k n) := by cases f <;> rfl
    dsimp only [sitePair,h]
    have hp := project_fields w (k n) (S n) (T n) i x y
    rw [hS,hT] at hp
    rw [hr,← hp]
    congr 1
    ring
  simp_rw [means] at ub
  simpa only [empiricalPhase,phys,err,L] using ub
end
end Cue.Routing
