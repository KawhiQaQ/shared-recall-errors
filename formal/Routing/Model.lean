module
public import Cue
@[expose] public section
namespace Cue.Routing
open Finset Filter
open scoped Topology
noncomputable section

/-- p counts the memories in addition to the clamped and rival memories. -/
abbrev Patterns (n p : ℕ) := Fin n → Fin (p+2) → Bool
abbrev Disorder (n p : ℕ) := Patterns n p × Patterns n p
abbrev Spins (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Fin n → Finset (Fin n)

def sign (v : Bool) : ℝ := if v then 1 else -1
def values {n} (s : Spins n) (i : Fin n) := sign (s i)
def target {n p} (w : Disorder n p) : Spins n := fun i => w.1 i 0
def rival {n p} (w : Disorder n p) : Spins n := fun i => w.1 i 1

def feedback {n p} (w : Disorder n p) (i j : Fin n) : ℝ :=
  (∑ m, sign (w.1 i m)*sign (w.1 j m))/n

def field {n p} (w : Disorder n p) (S : Mask n) (i : Fin n) : ℝ :=
  (∑ m, sign (w.1 i m) * ∑ j ∈ S i, sign (w.2 j 0)*sign (w.2 j m))/(S i).card

def H {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) : ℝ :=
  Cue.energy (feedback w) (fun i => g*field w S i) (values s)

def flip {n} (s : Spins n) (i : Fin n) : Spins n := Function.update s i (!(s i))

def Step {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (s t : Spins n) : Prop :=
  (∃ i, t = flip s i) ∧ H w S g t < H w S g s

def Stable {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) : Prop :=
  ∀ i, H w S g s ≤ H w S g (flip s i)

inductive Family where | ground | allStable | fromRival
deriving DecidableEq

def allowed : Family → ℝ → Prop
  | .ground, g => 0 < g
  | .allStable, g => 1 < g
  | .fromRival, g => 0 < g ∧ g < 1

def reference {n p} (family : Family) (w : Disorder n p) := match family with
  | .fromRival => rival w
  | _ => target w

def member {n p} (f : Family) (w : Disorder n p) (S : Mask n) (g : ℝ) (s : Spins n) : Prop :=
  match f with
  | .ground => ∀ t, H w S g s ≤ H w S g t
  | .allStable => Stable w S g s
  | .fromRival => Relation.ReflTransGen (Step w S g) (rival w) s ∧ Stable w S g s

def defects {n} (z s : Spins n) := univ.filter (fun i => s i ≠ z i)
def predicted {n p} (z : Spins n) (w : Disorder n p) (S : Mask n) (g : ℝ) :=
  univ.filter (fun i => 1+g*sign (z i)*field w S i < 0)

def share {n} (A B : Finset (Fin n)) : ℝ :=
  (2*((A ∩ B).card:ℝ))/(A.card+B.card)

/-- Exact probability under independently uniform binary entries of both banks. -/
def prob {n p} (event : Disorder n p → Prop) : ℝ := by
  classical
  exact ((univ.filter event).card:ℝ)/Fintype.card (Disorder n p)

structure Designs where
  other : ℝ → ℕ → ℕ
  fanIn : ℝ → ℕ → ℕ
  first : (α : ℝ) → (n : ℕ) → Mask n
  second : (α : ℝ) → (n : ℕ) → Mask n
  degrees : ∀ α n i, ((first α n) i).card = fanIn α n ∧ ((second α n) i).card = fanIn α n
  fanIn_infty : ∀ α > 0, Tendsto (fanIn α) atTop atTop
  sparse : ∀ α > 0, Tendsto (fun n => (fanIn α n:ℝ)/(n:ℝ)) atTop (𝓝 0)
  load : ∀ α > 0, Tendsto (fun n => ((other α n:ℝ)+1)/(fanIn α n:ℝ)) atTop (𝓝 α)

/-- A pair of ordered limits for vanishing probabilities. -/
def rare (failure : ℝ → ℕ → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, failure α n < δ

theorem ground_stable {n p} {w : Disorder n p} {S g s}
    (h : member .ground w S g s) : Stable w S g s :=
  fun i => h (flip s i)

theorem finite_ground_exists {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) :
    ∃ s, member .ground w S g s := by
  classical
  obtain ⟨s, _, h⟩ := Finset.exists_min_image (Finset.univ : Finset (Spins n))
    (H w S g) Finset.univ_nonempty
  exact ⟨s,fun t => h t (Finset.mem_univ t)⟩

end
end Cue.Routing
