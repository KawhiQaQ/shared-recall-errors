module
public import Mathlib

@[expose] public section

/-! Finite deterministic implications used in the recall proof.
Probability limits and Gaussian integration are proved in the research report. -/
namespace Cue
open Finset
variable {ι : Type*} [Fintype ι]

def pair (x y : ι → ℝ) : ℝ := ∑ i, x i * y i
def applyK (K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, K i j * x j
noncomputable def energy (K : ι → ι → ℝ) (h x : ι → ℝ) : ℝ :=
  -pair x (applyK K x) / 2 - pair x h

theorem pair_symm (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    pair x (applyK K y) = pair y (applyK K x) := by
  unfold pair applyK
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs j i]
  ring

private theorem pair_left (x u v : ι → ℝ) :
    pair (fun i => x i - 2*u i) v = pair x v - 2*pair u v := by
  unfold pair
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_right (x u v : ι → ℝ) :
    pair v (fun i => x i - 2*u i) = pair v x - 2*pair v u := by
  unfold pair
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem action_sub (K : ι → ι → ℝ) (x u : ι → ℝ) :
    applyK K (fun i => x i - 2*u i) = fun i => applyK K x i - 2*applyK K u i := by
  funext i
  unfold applyK
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem flip_energy (K : ι → ι → ℝ) (hs : ∀ i j, K i j = K j i) (h x u : ι → ℝ) :
    energy K h (fun i => x i - 2*u i) - energy K h x =
    2 * (pair u (applyK K x) + pair u h - pair u (applyK K u)) := by
  unfold energy
  rw [action_sub, pair_left, pair_right, pair_right, pair_left, pair_symm K hs x u]
  ring

/-- A one-spin non-increasing trajectory cannot cross an energy shell. -/
theorem shell_trap (D : ℕ → ℕ) (E : ℕ → ℝ) (R : ℕ) (h0 : D 0 < R)
    (step : ∀ t, D (t+1) ≤ D t + 1) (down : ∀ t, E t ≤ E 0)
    (barrier : ∀ t, D t = R → E 0 < E t) : ∀ t, D t < R := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h := step t
    by_contra! hh
    have eq : D (t+1) = R := by omega
    exact (not_lt_of_ge (down (t+1))) (barrier (t+1) eq)

/-- Near-threshold sites and large field changes cover every sign disagreement. -/
theorem sign_cover (margin shift : ℝ) (spin : ℝ) (t : ℝ)
    (binary : spin = 1 ∨ spin = -1) (stable : 0 ≤ spin * (margin + shift))
    (outside : t < |margin|) (small : |shift| ≤ t) :
    (spin = -1 ↔ margin < 0) := by
  rcases binary with h|h <;> subst spin
  · simp only [one_mul] at stable
    have hp := le_abs_self shift
    constructor
    · norm_num
    · intro hm
      rw [abs_of_neg hm] at outside
      linarith
  · have hn := neg_abs_le shift
    constructor
    · intro _
      by_contra! hm
      rw [abs_of_nonneg hm] at outside
      linarith
    · intro _
      rfl

/-- A relative set-error bootstrap, valid even for highly correlated rows. -/
theorem relative_sandwich (r p diff a b : ℝ) (hr : r-p ≤ diff) (hp : p-r ≤ diff)
    (hu : diff ≤ a*p + b*r) :
    (1-b)*r ≤ (1+a)*p ∧ (1-a)*p ≤ (1+b)*r := by
  constructor <;> nlinarith

omit [Fintype ι] in
theorem stable_error_sum (F : Finset ι) (margin kick : ι → ℝ)
    (h : ∀ i ∈ F, margin i - 2*kick i ≤ 0) :
    ∑ i ∈ F, margin i ≤ 2 * ∑ i ∈ F, kick i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by linarith [h i hi])

omit [Fintype ι] in
theorem intersection_transfer [DecidableEq ι] (A B C D : Finset ι) :
    (A ∩ B) \ (C ∩ D) ⊆ (A \ C) ∪ (B \ D) := by
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at *
  tauto

/-- Summed bound taking actual terminal disagreements to sites with small margins
or to the squared norm of the accumulated field correction. -/
theorem mismatch_mass (margin shift spin : ι → ℝ) (t : ℝ) (ht : 0 < t)
    (binary : ∀ i, spin i = 1 ∨ spin i = -1)
    (stable : ∀ i, 0 ≤ spin i * (margin i + shift i)) :
    (∑ i, if ¬ (spin i = -1 ↔ margin i < 0) then t^2 else 0) ≤
    (∑ i, if |margin i| ≤ t then t^2 else 0) + ∑ i, (shift i)^2 := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : spin i = -1 ↔ margin i < 0
  · simp only [not_true_eq_false, ite_false, h]
    split <;> positivity
  · simp only [h, not_false_eq_true, ite_true]
    by_cases band : |margin i| ≤ t
    · simp [band, sq_nonneg]
    · simp only [band, ite_false, zero_add]
      have big : t < |shift i| := by
        by_contra! hs
        exact h (sign_cover (margin i) (shift i) (spin i) t (binary i)
          (stable i) (lt_of_not_ge band) hs)
      have prod := mul_nonneg (show 0 ≤ |shift i| - t by linarith)
        (show 0 ≤ |shift i| + t by positivity)
      rw [sub_mul, mul_add, mul_add] at prod
      nlinarith [sq_abs (shift i)]

/-- Relative terminal set error after closing the feedback term. -/
theorem terminal_relative_bound (r q diff a b : ℝ) (hq : 0 < q)
    (hb : 0 ≤ b) (h1 : b < 1) (hcount : r ≤ q + diff)
    (hcover : diff ≤ a*q + b*r) :
    diff/q ≤ (a+b)/(1-b) := by
  apply (div_le_div_iff₀ hq (by linarith : 0 < 1-b)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hcount hb]

/-- The scalar little-o conclusion once the probability and norm bounds
supply vanishing coefficients. The index can itself represent a sequence
in a deterministic diagonal extraction. -/
theorem terminal_relative_limit {A : Type*} {l : Filter A}
    (r q diff a b : A → ℝ) (ha : Filter.Tendsto a l (nhds 0))
    (hb : Filter.Tendsto b l (nhds 0))
    (facts : ∀ i, 0 < q i ∧ 0 ≤ b i ∧ b i < 1 ∧ 0 ≤ diff i ∧
      r i ≤ q i + diff i ∧ diff i ≤ a i*q i + b i*r i) :
    Filter.Tendsto (fun i => diff i/q i) l (nhds 0) := by
  have upper : Filter.Tendsto (fun i => (a i+b i)/(1-b i)) l (nhds 0) := by
    have h := (ha.add hb).div ((tendsto_const_nhds (x := (1:ℝ))).sub hb)
      (by norm_num : (1:ℝ) - 0 ≠ 0)
    change Filter.Tendsto (fun i => (a i+b i)/(1-b i)) l (nhds ((0+0:ℝ)/(1-0))) at h
    simpa using h
  apply squeeze_zero (fun i => div_nonneg (facts i).2.2.2.1 (facts i).1.le) _ upper
  intro i
  obtain ⟨hpos,hb0,hlt,_,hc,hf⟩ := facts i
  exact terminal_relative_bound _ _ _ _ _ hpos hb0 hlt hc hf

noncomputable def mass (P : ι → Prop) : ℝ := by
  classical
  exact ∑ i, if P i then (1:ℝ) else 0

private theorem scale_mass (P : ι → Prop) [DecidablePred P] (c : ℝ) :
    c * mass P = ∑ i, if P i then c else 0 := by
  classical
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

/-- Finite, end-to-end transfer from an actual stable binary configuration,
a band bound and a feedback-power bound to *relative* error-set disagreement. -/
theorem terminal_set_certificate (margin kick spin : ι → ℝ) (t a b : ℝ)
    (ht : 0 < t) (hb : 0 ≤ b) (h1 : b < 1)
    (binary : ∀ i, spin i = 1 ∨ spin i = -1)
    (stable : ∀ i, 0 ≤ spin i * (margin i + kick i))
    (hq : 0 < mass (fun i => margin i < 0))
    (band : mass (fun i => |margin i| ≤ t) ≤ a * mass (fun i => margin i < 0))
    (power : ∑ i, (kick i)^2 ≤ t^2 * (b * mass (fun i => spin i = -1))) :
    mass (fun i => ¬ (spin i = -1 ↔ margin i < 0)) / mass (fun i => margin i < 0)
    ≤ (a+b)/(1-b) := by
  classical
  let r := mass (fun i => spin i = -1)
  let q := mass (fun i => margin i < 0)
  let d := mass (fun i => ¬ (spin i = -1 ↔ margin i < 0))
  have count : r ≤ q+d := by
    dsimp [r,q,d,mass]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : spin i = -1 <;> by_cases k : margin i < 0 <;> simp [h,k]
  have cover := mismatch_mass margin kick spin t ht binary stable
  rw [← scale_mass, ← scale_mass] at cover
  have core : t^2*d ≤ t^2*(a*q+b*r) := by
    calc
      t^2*d ≤ t^2 * mass (fun i => |margin i| ≤ t) + ∑ i, (kick i)^2 := cover
      _ ≤ t^2 * (a*q) + t^2 * (b*r) :=
        add_le_add (mul_le_mul_of_nonneg_left band (sq_nonneg _)) power
      _ = _ := by ring
  have hc : d ≤ a*q+b*r := le_of_mul_le_mul_left core (sq_pos_of_pos ht)
  exact terminal_relative_bound r q d a b hq hb h1 count hc

#print axioms terminal_set_certificate
#print axioms terminal_relative_bound
#print axioms terminal_relative_limit

#print axioms mismatch_mass
#print axioms flip_energy
#print axioms shell_trap
#print axioms sign_cover
#print axioms relative_sandwich
#print axioms stable_error_sum
#print axioms intersection_transfer
end Cue
