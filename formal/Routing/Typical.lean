module
public import Routing.Concentration
@[expose] public section
namespace Cue.Routing
open Filter Set
open scoped Topology
noncomputable section

abbrev Sample (p : ℕ → ℕ) := (n : ℕ) × Disorder n (p n)

/-- Large-array high-probability events under the actual uniform finite disorder. -/
def typical (p : ℕ → ℕ) : Filter (Sample p) where
  sets := {A | Tendsto (fun n => prob fun w => (⟨n,w⟩ : Sample p) ∉ A) atTop (𝓝 0)}
  univ_sets := by simp [prob]
  sets_of_superset := by
    intro A B h hAB
    exact fails_mono (.of_forall fun n w hb ha => hb (hAB ha)) h
  inter_sets := by
    intro A B hA hB
    exact fails_mono (.of_forall fun n w h => not_and_or.mp h) (fails_union hA hB)

theorem typical_iff {p : ℕ → ℕ} {P : Sample p → Prop} :
    (∀ᶠ s in typical p, P s) ↔ Tendsto (fun n => prob fun w => ¬P ⟨n,w⟩) atTop (𝓝 0) := Iff.rfl

theorem typical_size (p : ℕ → ℕ) : Tendsto (fun s : Sample p => s.1) (typical p) atTop := by
  apply tendsto_atTop.mpr
  intro k
  apply typical_iff.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn,prob]

theorem concentrate_iff {p : ℕ → ℕ} {X : Observable p} {x : ℝ} :
    Concentrates X x ↔ Tendsto (fun s : Sample p => X s.1 s.2) (typical p) (𝓝 x) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    apply typical_iff.mpr
    apply fails_mono _ (h (ε/2) (half_pos hε))
    filter_upwards with n w b
    change ¬ |X n w-x| < ε at b
    linarith
  · intro h ε hε
    have hh := typical_iff.mp (Metric.tendsto_nhds.mp h ε hε)
    apply fails_mono _ hh
    filter_upwards with n w b
    change ¬ |X n w-x| < ε
    linarith

theorem rare_from_typical {p : ℝ → ℕ → ℕ} {P : (a : ℝ) → Sample (p a) → Prop}
    (h : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ s in typical (p a), ¬P a s) :
    rare (fun a n => prob fun w => P a ⟨n,w⟩) := by
  intro δ hδ
  filter_upwards [h] with a ha
  have hh := typical_iff.mp ha
  simpa only [not_not] using hh.eventually_lt_const hδ
end
end Cue.Routing
