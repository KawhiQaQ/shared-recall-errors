module
public import Routing.Model
public import Routing.Gaussian

@[expose] public section
namespace Cue.Routing
open Finset Set Filter Real
open scoped Topology
noncomputable section

def coeff (g : ℝ) : Family → ℝ
  | .fromRival => (1-g)/g
  | _ => (1+g)/g

def q (α g : ℝ) (f : Family) : ℝ :=
  match f with
  | .fromRival => (upperTail ((1-g)/g/√α) + upperTail ((1+g)/g/√α))/2
  | _ => upperTail ((1+g)/g/√α)

def symCount {n} (A B : Finset (Fin n)) : ℝ := ((A \ B) ∪ (B \ A)).card

/-- The first theorem's relative site and defect-density conclusions. Each
failure event existentially quantifies over states, so the estimate is uniform. -/
def SiteLaw (D : Designs) (f : Family) (g : ℝ) : Prop :=
  ∀ ε > (0:ℝ), rare fun α n => @prob n (D.other α n) fun w =>
    ∃ s, member f w (D.first α n) g s ∧
      let F := defects (reference f w) s
      let L := predicted (reference f w) w (D.first α n) g
      let N := n*q α g f
      (symCount F L / N > ε ∨ |(F.card:ℝ)/N-1| > ε)

def BarrierLaw (D : Designs) (g : ℝ) : Prop :=
  ∀ᶠ α in 𝓝[>] (0:ℝ), ∃ R ∈ Ioo (0:ℝ) (1/8), ∃ h > (0:ℝ),
    Tendsto (fun n => @prob n (D.other α n) fun w =>
      (∃ s, (defects (rival w) s).card = ⌊R*n⌋₊ ∧
        H w (D.first α n) g s - H w (D.first α n) g (rival w) < h*n) ∨
      ((defects (rival w) (target w)).card:ℝ) ≤ (R+1/8)*n) atTop (𝓝 0)

/-- The all-strong-gain macroscopic claim in its fixed-alpha, high-probability form. -/
def StrongGainLaw (D : Designs) (g : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ α in 𝓝[>] (0:ℝ),
    Tendsto (fun n => @prob n (D.other α n) fun w =>
      ∃ s, Stable w (D.first α n) g s ∧
        ((defects (target w) s).card:ℝ) > ε*n) atTop (𝓝 0)

def replacement {n} (S T : Mask n) (i : Fin n) := (S i \ T i).card

structure CommonChange (D : Designs) where
  k : ℝ → ℕ → ℕ
  uniform : ∀ α n i, replacement (D.first α n) (D.second α n) i = k α n
  delta : ℝ → ℝ
  inside : ∀ α > 0, Tendsto (fun n => (k α n:ℝ)/(D.fanIn α n:ℝ)) atTop (𝓝 (delta α))

def RetentionAt (D : Designs) (f : Family) (g targetShare : ℝ) : Prop :=
  ∀ ε > (0:ℝ), rare fun α n => @prob n (D.other α n) fun w =>
    ∃ s t, member f w (D.first α n) g s ∧ member f w (D.second α n) g t ∧
      |share (defects (reference f w) s) (defects (reference f w) t) - targetShare| > ε

/-- The finite and divergent replacement regimes are both part of the routing law. -/
def RouteLaw (D : Designs) (f : Family) (g : ℝ) (C : CommonChange D) : Prop :=
  (∀ c ≥ (0:ℝ), Tendsto (fun α => C.delta α / α) (𝓝[>] 0) (𝓝 c) →
      RetentionAt D f g (kernel (coeff g f) c)) ∧
  (Tendsto (fun α => C.delta α / α) (𝓝[>] 0) atTop → RetentionAt D f g 0)

structure Classes (D : Designs) (m : ℕ) where
  group : (α : ℝ) → (n : ℕ) → Fin n → Fin m
  weight : Fin m → ℝ
  weight_pos : ∀ j, 0 < weight j
  weight_sum : ∑ j, weight j = 1
  proportions : ∀ α > 0, ∀ j, Tendsto (fun n =>
    (((univ.filter (fun i => group α n i = j)).card:ℝ)/n)) atTop (𝓝 (weight j))
  k : Fin m → ℝ → ℕ → ℕ
  uniform : ∀ α n i, replacement (D.first α n) (D.second α n) i = k (group α n i) α n
  delta : Fin m → ℝ → ℝ
  limit : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ limit j
  inside : ∀ α > 0, ∀ j, Tendsto (fun n => (k j α n:ℝ)/(D.fanIn α n:ℝ)) atTop (𝓝 (delta j α))
  outside : ∀ j, Tendsto (fun α => delta j α / α) (𝓝[>] 0) (𝓝 (limit j))

def AllocationLaw {m} (D : Designs) (f : Family) (g : ℝ) (C : Classes D m) : Prop :=
  let b := coeff g f
  let shared := ∑ j, C.weight j * kernel b (C.limit j)
  let uniform := kernel b (∑ j, C.weight j * C.limit j)
  RetentionAt D f g shared ∧ uniform ≤ shared ∧
  (uniform = shared ↔ ∀ i j, C.limit i = C.limit j)

def TerminalTheorem : Prop :=
  (∀ D f g, allowed f g → SiteLaw D f g) ∧
  (∀ D g, allowed .fromRival g → BarrierLaw D g) ∧
  (∀ D g, allowed .allStable g → StrongGainLaw D g)

def RoutingTheorem : Prop := ∀ D f g, allowed f g → ∀ C, RouteLaw D f g C

def AllocationTheorem : Prop := ∀ m D f g, allowed f g → ∀ C : Classes D m, AllocationLaw D f g C

/-- This part of the allocation theorem is independent of the endpoint probability transfer. -/
theorem allocation_comparison {m} {D : Designs} {f : Family} {g : ℝ}
    (hg : allowed f g) (C : Classes D m) :
    let b := coeff g f
    let shared := ∑ j, C.weight j * kernel b (C.limit j)
    let uniform := kernel b (∑ j, C.weight j * C.limit j)
    uniform ≤ shared ∧ (uniform = shared ↔ ∀ i j, C.limit i = C.limit j) := by
  have hp : 0 < coeff g f := by
    cases f with
    | ground => exact div_pos (by change 0 < g at hg; linarith) hg
    | allStable =>
      change 1 < g at hg
      exact div_pos (by linarith) (by linarith)
    | fromRival =>
      exact div_pos (sub_pos.mpr hg.2) hg.1
  exact allocation _ hp _ _ C.weight_pos C.weight_sum C.nonneg

end
end Cue.Routing
