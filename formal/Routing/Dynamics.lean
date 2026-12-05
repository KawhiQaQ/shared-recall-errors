module
public import Routing.Model
@[expose] public section
open Finset Filter
namespace Cue.Routing
noncomputable section
variable {n p : ℕ}

theorem feedback_symm (w : Disorder n p) (i j : Fin n) : feedback w i j = feedback w j i := by
  simp only [feedback,mul_comm]

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem feedback_diag (w : Disorder n p) (i : Fin n) : feedback w i i = (p+2:ℕ)/ (n:ℝ) := by
  simp [feedback,sign_sq]

/-- One-flip stable endpoints exist starting at every configuration, allowing
every energy-decreasing asynchronous order and retaining the spin on ties. -/
theorem reachable_stable_exists (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) :
    ∃ t, Relation.ReflTransGen (Step w S g) s t ∧ Stable w S g t := by
  classical
  let reach := univ.filter (Relation.ReflTransGen (Step w S g) s)
  have hs : s ∈ reach := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image reach (H w S g) ⟨s,hs⟩
  have hr := (mem_filter.mp ht).2
  refine ⟨t,hr,fun i => ?_⟩
  by_contra! h
  have hstep : Step w S g t (flip t i) := ⟨⟨i,rfl⟩,h⟩
  exact (not_le.mpr h) (hmin _ (mem_filter.mpr ⟨mem_univ _,hr.tail hstep⟩))

theorem member_stable (f : Family) (w : Disorder n p) (S : Mask n) (g : ℝ) {s}
    (h : member f w S g s) : Stable w S g s := by
  cases f with
  | ground => exact ground_stable h
  | allStable => exact h
  | fromRival => exact h.2

/-- Exact increment from flipping one physical site, with the diagonal subtracted. -/
theorem spin_flip_cost (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) (i : Fin n) :
    H w S g (flip s i)-H w S g s =
    2*(values s i*(Cue.applyK (feedback w) (values s) i+g*field w S i)-feedback w i i) := by
  classical
  let u : Fin n → ℝ := fun j => if i=j then values s i else 0
  have h (j : Fin n) : values (flip s i) j = values s j - 2*u j := by
    by_cases hij : i=j
    · subst j
      cases hsi : s i <;> norm_num [values,flip,sign,u,hsi]
    · simp [values,flip,u,hij,Ne.symm hij,Function.update_of_ne]
  have pair_u (v : Fin n → ℝ) : Cue.pair u v = values s i * v i := by
    simp [u,Cue.pair,ite_mul]
  have ap : Cue.applyK (feedback w) u i = feedback w i i * values s i := by
    simp [u,Cue.applyK,mul_ite]
  have hh := Cue.flip_energy (feedback w) (feedback_symm w) (fun j => g*field w S j) (values s) u
  unfold H
  rw [funext h,hh,pair_u,pair_u,pair_u,ap]
  have hs := sign_sq (s i)
  change values s i * values s i = 1 at hs
  linear_combination -(2*feedback w i i)*hs

theorem stable_iff_local (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) :
    Stable w S g s ↔ ∀ i, feedback w i i ≤
      values s i * (Cue.applyK (feedback w) (values s) i + g*field w S i) := by
  constructor <;> intro h i <;> have hh := h i <;> have hc := spin_flip_cost w S g s i <;> linarith

def supportedFlip (z s : Spins n) (i : Fin n) : ℝ := if s i = z i then 0 else values z i

theorem state_decomposition (z s : Spins n) :
    values s = fun i => values z i - 2*supportedFlip z s i := by
  funext i
  cases hi : s i <;> cases hj : z i <;> norm_num [values,supportedFlip,sign,hi,hj]

def margin (z : Spins n) (w : Disorder n p) (S : Mask n) (g : ℝ) (i : Fin n) :=
  1+g*values z i*field w S i

def residual (z : Spins n) (w : Disorder n p) (i : Fin n) :=
  Cue.applyK (feedback w) (values z) i-values z i

def kick (z s : Spins n) (w : Disorder n p) (i : Fin n) :=
  values z i*(residual z w i-2*Cue.applyK (feedback w) (supportedFlip z s) i)

private theorem apply_decomp (z s : Spins n) (w : Disorder n p) (i : Fin n) :
    Cue.applyK (feedback w) (values s) i = Cue.applyK (feedback w) (values z) i -
      2*Cue.applyK (feedback w) (supportedFlip z s) i := by
  rw [state_decomposition z s]
  unfold Cue.applyK
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physical_stability (w : Disorder n p) (S : Mask n) (g : ℝ) (z s : Spins n)
    (hs : Stable w S g s) (i : Fin n) :
    0 ≤ (values z i*values s i)*(margin z w S g i+kick z s w i) := by
  have hh := (stable_iff_local w S g s).mp hs i
  have hd : 0 ≤ feedback w i i := by rw [feedback_diag]; positivity
  have hsq : values z i * values z i = 1 := sign_sq _
  have eq : margin z w S g i+kick z s w i =
      values z i*(Cue.applyK (feedback w) (values s) i + g*field w S i) := by
    rw [apply_decomp z s w i]
    unfold margin kick residual
    nlinarith
  rw [eq]
  calc
    0 ≤ values s i*(Cue.applyK (feedback w) (values s) i+g*field w S i) := hd.trans hh
    _ = _ := by rw [show ∀ x y t : ℝ, x*y*(x*t)=(x*x)*(y*t) by intros; ring, hsq,one_mul]


/-- A scheduled visit keeps the current spin whenever the alternative has equal energy. -/
def visit (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) (i : Fin n) :=
  if H w S g (flip s i) < H w S g s then flip s i else s

/-- Every fair asynchronous schedule actually settles, and its stable endpoint
is reachable by the strict Step relation used by the three formal statements. -/
theorem fair_termination (w : Disorder n p) (S : Mask n) (g : ℝ) (trajectory : ℕ → Spins n)
    (schedule : ℕ → Fin n) (fair : ∀ i N, ∃ k ≥ N, schedule k = i)
    (updates : ∀ k, trajectory (k+1) = visit w S g (trajectory k) (schedule k)) :
    ∃ N, (∀ k ≥ N, trajectory k = trajectory N) ∧ Stable w S g (trajectory N) ∧
      Relation.ReflTransGen (Step w S g) (trajectory 0) (trajectory N) := by
  classical
  let E := H w S g
  have step (k : ℕ) : trajectory (k+1) = trajectory k ∨ Step w S g (trajectory k) (trajectory (k+1)) := by
    rw [updates,visit]
    split_ifs with h
    · exact Or.inr ⟨⟨_,rfl⟩,h⟩
    · exact Or.inl rfl
  have down : Antitone (fun k => E (trajectory k)) := by
    apply antitone_nat_of_succ_le
    intro k
    rcases step k with h|h
    · exact (congrArg E h).le
    · exact h.2.le
  let seen := univ.filter (fun s => ∃ k, trajectory k = s)
  have seen_at (k : ℕ) : trajectory k ∈ seen := mem_filter.mpr ⟨mem_univ _,k,rfl⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image seen E ⟨trajectory 0,seen_at 0⟩
  obtain ⟨N,rfl⟩ := (mem_filter.mp hs).2
  have hold (k : ℕ) (hk : N ≤ k) : trajectory (k+1) = trajectory k := by
    rcases step k with h|h
    · exact h
    · exact False.elim ((not_lt_of_ge (hmin _ (seen_at (k+1)))) (h.2.trans_le (down hk)))
  have const (k : ℕ) (hk : N ≤ k) : trajectory k = trajectory N := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hold k hk).trans ih
  refine ⟨N,const,?_,?_⟩
  · intro i
    obtain ⟨k,hk,hki⟩ := fair i N
    by_contra! hbad
    have hv := updates k
    rw [hold k hk,const k hk,hki,visit,ite_eq_left hbad] at hv
    exact (ne_of_lt hbad) (congrArg E hv.symm)
  · have reachable (k : ℕ) : Relation.ReflTransGen (Step w S g) (trajectory 0) (trajectory k) := by
      induction k with
      | zero => exact .refl
      | succ k ih =>
        rcases step k with h|h
        · simpa [h] using ih
        · exact ih.tail h
    exact reachable N

end
end Cue.Routing
