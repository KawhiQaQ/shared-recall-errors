module
public import Routing.Transfer
@[expose] public section
namespace Cue.Routing
open Finset Filter Set
open scoped Topology
noncomputable section
variable {p : ℕ → ℕ}
abbrev Observable (p : ℕ → ℕ) := (n : ℕ) → Disorder n (p n) → ℝ

def Concentrates (X : Observable p) (x : ℝ) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun n => prob fun w => ε < |X n w-x|) atTop (𝓝 0)

theorem prob_nonneg' {n p} (A : Disorder n p → Prop) : 0 ≤ prob A := by unfold prob; positivity

theorem fails_mono {A B : (n : ℕ) → Disorder n (p n) → Prop}
    (h : ∀ᶠ n in atTop, ∀ w, A n w → B n w)
    (ht : Tendsto (fun n => prob (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (A n)) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => prob_nonneg' _) (h.mono fun _ hh => prob_mono hh) ht

theorem fails_union {A B : (n : ℕ) → Disorder n (p n) → Prop}
    (hA : Tendsto (fun n => prob (A n)) atTop (𝓝 0)) (hB : Tendsto (fun n => prob (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => prob (fun w => A n w ∨ B n w)) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => prob_nonneg' _) (fun _ => prob_or _ _) (by simpa using hA.add hB)

theorem Concentrates.add {X Y : Observable p} {x y : ℝ} (hX : Concentrates X x) (hY : Concentrates Y y) :
    Concentrates (fun n w => X n w+Y n w) (x+y) := by
  intro ε hε
  apply fails_mono _ (fails_union (hX _ (half_pos hε)) (hY _ (half_pos hε)))
  filter_upwards with n w h
  by_contra! bad
  have hh := abs_add_le (X n w-x) (Y n w-y)
  grind

theorem Concentrates.deterministic {s : ℕ → ℝ} {x : ℝ} (h : Tendsto s atTop (𝓝 x)) :
    Concentrates (p := p) (fun n _ => s n) x := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  have he : ¬ ε < |s n-x| := not_lt_of_ge (le_of_lt hn)
  simp [prob,he]

theorem Concentrates.mul {X Y : Observable p} {x y : ℝ} (hX : Concentrates X x) (hY : Concentrates Y y) :
    Concentrates (fun n w => X n w*Y n w) (x*y) := by
  intro ε hε
  have ct : ContinuousAt (fun z : ℝ×ℝ => z.1*z.2) (x,y) := by fun_prop
  obtain ⟨d,hd,hclose⟩ := Metric.continuousAt_iff.mp ct ε hε
  apply fails_mono _ (fails_union (hX _ (half_pos hd)) (hY _ (half_pos hd)))
  filter_upwards with n w h
  by_contra! bad
  apply (not_lt_of_ge (hclose (x := (X n w,Y n w)) _).le) h
  rw [Prod.dist_eq,max_lt_iff]
  change |X n w-x| < d ∧ |Y n w-y| < d
  exact ⟨by linarith [bad.1],by linarith [bad.2]⟩

theorem Concentrates.finset_sum {ι : Type*} (s : Finset ι) {X : ι → Observable p} {x : ι → ℝ}
    (h : ∀ i ∈ s, Concentrates (X i) (x i)) :
    Concentrates (fun n w => ∑ i ∈ s, X i n w) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Concentrates.deterministic (p := p) (tendsto_const_nhds (x := (0:ℝ))))
  | insert a s ha ih =>
    simpa [ha] using (h a (mem_insert_self a s)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

end
end Cue.Routing
