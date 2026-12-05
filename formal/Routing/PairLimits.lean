module
public import Routing.JointMass
public import Routing.Concentration
@[expose] public section
namespace Cue.Routing
open Finset Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

def routeComponent (b α δ : ℝ) := rotatedRetention (b/√α) (√(δ/(2-δ)))
def jointDensity (α δ g : ℝ) (f : Family) :=
  (branchLaw f α δ : Measure _).real (bothBelow (-(1/g)))

theorem allowed_pos {f : Family} {g : ℝ} (h : allowed f g) : 0 < g := by
  cases f with
  | ground => exact h
  | allStable => exact lt_trans zero_lt_one h
  | fromRival => exact h.1

theorem coeff_pos {f : Family} {g : ℝ} (h : allowed f g) : 0 < coeff g f := by
  have hp := allowed_pos h
  cases f with
  | fromRival => exact div_pos (sub_pos.mpr h.2) hp
  | ground | allStable => exact div_pos (by linarith) hp

theorem branch_density (f : Family) {α δ g : ℝ} (hα : 0 < α) (hδ : δ ∈ Icc (0:ℝ) 1) (hg : 0 < g) :
    jointDensity α δ g f =
    let a := (1-g)/g
    let b := (1+g)/g
    let x := upperTail (a/√α)*routeComponent a α δ
    let y := upperTail (b/√α)*routeComponent b α δ
    match f with
    | .fromRival => (x+y)/2
    | _ => y := by
  have ea : (-1:ℝ) - -(1/g) = (1-g)/g := by field_simp <;> ring
  have eb : (1:ℝ) - -(1/g) = (1+g)/g := by field_simp <;> ring
  cases f with
  | ground | allStable =>
    simp only [jointDensity,branchLaw,joint_mass _ _ hα hδ,eb,routeComponent]
  | fromRival =>
    unfold jointDensity branchLaw
    rw [mixture_real,joint_mass _ _ hα hδ,joint_mass _ _ hα hδ,ea,eb,add_comm]
    rfl

theorem negligible_weight {ι : Type*} {l : Filter ι} {w x y : ι → ℝ} {t : ℝ}
    (hw : Tendsto w l (𝓝 0)) (hx : Tendsto x l (𝓝 t)) (hy : ∀ᶠ i in l, y i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => (x i+w i*y i)/(1+w i)) l (𝓝 t) := by
  have hwy : Tendsto (fun i => w i*y i) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hw.abs)
    filter_upwards [hy] with i hi
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hi.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hi.2
  have hn : Tendsto (fun i => x i+w i*y i) l (𝓝 (t+0)) := hx.add hwy
  have hd : Tendsto (fun i => (1:ℝ)+w i) l (𝓝 (1+0)) := tendsto_const_nhds.add hw
  have both := hn.div hd (show (1:ℝ)+0 ≠ 0 by norm_num)
  change Tendsto (fun i => (x i+w i*y i)/(1+w i)) l (𝓝 ((t+0)/(1+0))) at both
  simpa only [add_zero,div_one] using both

theorem branch_scale {δ : ℝ → ℝ} {g v : ℝ} {f : Family} (hg : allowed f g)
    (hd : ∀ᶠ α in 𝓝[>] (0:ℝ), δ α ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun α => routeComponent (coeff g f) α (δ α)) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun α => jointDensity α (δ α) g f / q α g f) (𝓝[>] 0) (𝓝 v) := by
  have hp := allowed_pos hg
  cases f with
  | ground | allStable =>
    apply h.congr'
    filter_upwards [hd,self_mem_nhdsWithin] with α hδ (ha : 0 < α)
    rw [branch_density _ ha hδ hp]
    simp [coeff,q,(tail_pos _).ne']
  | fromRival =>
    let a := (1-g)/g
    let b := (1+g)/g
    have ha : 0 < a := coeff_pos hg
    have hab : a < b := (div_lt_div_iff_of_pos_right hp).mpr (by linarith)
    have hwt := faster_tail ha hab
    have hu : ∀ᶠ α in 𝓝[>] (0:ℝ), routeComponent b α (δ α) ∈ Icc (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact rotated_unit (div_nonneg (ha.trans hab).le (sqrt_nonneg _)) (sqrt_nonneg _)
    apply (negligible_weight hwt h hu).congr'
    filter_upwards [hd,self_mem_nhdsWithin] with α hδ (hα : 0 < α)
    rw [branch_density _ hα hδ hp]
    change (_+upperTail (b/√α)/upperTail (a/√α)*_)/(1+upperTail (b/√α)/upperTail (a/√α)) =
      ((upperTail (a/√α)*_+upperTail (b/√α)*_)/2)/((upperTail (a/√α)+upperTail (b/√α))/2)
    dsimp only [coeff]
    field_simp [(tail_pos (a/√α)).ne', (add_pos (tail_pos (a/√α)) (tail_pos (b/√α))).ne']
    rfl
end
end Cue.Routing
