module
public import Routing.PairLimits
@[expose] public section
namespace Cue.Routing
open Finset Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

def commonSites {n p} (f : Family) (w : Disorder n p) (S T : Mask n) (g : ℝ) :=
  predicted (reference f w) w S g ∩ predicted (reference f w) w T g

theorem field_fraction_both {n p} (f : Family) (w : Disorder n p) (S T : Mask n)
    (C : Finset (Fin n)) {g : ℝ} (hg : 0 < g) :
    fieldFraction f w S T C (bothBelow (-(1/g))) = ((C ∩ commonSites f w S T g).card:ℝ)/C.card := by
  classical
  have cmp (z x : ℝ) : z*x < -(1/g) ↔ 1+g*z*x < 0 := by
    rw [← neg_div,lt_div_iff₀ hg]
    constructor <;> intro hh <;> linarith [show z*x*g=g*z*x by ring]
  simp only [one_div] at cmp
  unfold fieldFraction
  congr 2
  apply congrArg Finset.card
  ext i
  simp [commonSites,predicted,bothBelow,coordinateBelow,coordinate,sitePair,cmp,and_assoc]

theorem design_overlap (D : Designs) {α δ : ℝ} (ha : 0 < α)
    (C : (n : ℕ) → Finset (Fin n)) (k : ℕ → ℕ)
    (hk : ∀ n, ∀ i ∈ C n, replacement (D.first α n) (D.second α n) i=k n)
    (hc : Tendsto (fun n => ((C n).card:ℝ)) atTop atTop)
    (hδ : Tendsto (fun n => (k n:ℝ)/D.fanIn α n) atTop (𝓝 δ)) :
    δ ∈ Icc (0:ℝ) 1 ∧
    Tendsto (fun n => ((D.fanIn α n-k n:ℕ):ℝ)/D.fanIn α n) atTop (𝓝 (1-δ)) := by
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (D.fanIn_infty α ha)
  have le : ∀ᶠ n in atTop, k n ≤ D.fanIn α n := by
    filter_upwards [hc.eventually (eventually_gt_atTop (0:ℝ))] with n h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C n).card by exact_mod_cast h)
    rw [← hk n i hi,← (D.degrees α n i).1]
    exact card_le_card sdiff_subset
  constructor
  · refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hδ (fun n => by positivity),?_⟩
    apply le_of_tendsto_of_tendsto hδ tendsto_const_nhds
    filter_upwards [le,hd.eventually (eventually_gt_atTop (0:ℝ))] with n h hp
    apply (div_le_iff₀ hp).mpr
    simpa using (Nat.cast_le.mpr h : (k n:ℝ) ≤ _)
  · apply (tendsto_const_nhds.sub hδ).congr'
    filter_upwards [le,hd.eventually (eventually_gt_atTop (0:ℝ))] with n h hp
    change 0 < (D.fanIn α n:ℝ) at hp
    rw [Nat.cast_sub h,sub_div,div_self hp.ne']

theorem class_joint (D : Designs) (f : Family) {g α δ : ℝ} (hg : 0 < g) (ha : 0 < α)
    (C : (n : ℕ) → Finset (Fin n)) (k : ℕ → ℕ)
    (hk : ∀ n, ∀ i ∈ C n, replacement (D.first α n) (D.second α n) i=k n)
    (hc : Tendsto (fun n => ((C n).card:ℝ)) atTop atTop)
    (hδ : Tendsto (fun n => (k n:ℝ)/D.fanIn α n) atTop (𝓝 δ)) :
    Concentrates (p := D.other α) (fun n w => ((C n ∩ commonSites f w (D.first α n) (D.second α n) g).card:ℝ)/(C n).card)
      (jointDensity α δ g f) := by
  have hl := design_overlap D ha C k hk hc hδ
  have hover (n i) (hi : i ∈ C n) :
      ((D.first α n i) ∩ (D.second α n i)).card = D.fanIn α n-k n := by
    have h := card_sdiff_add_card_inter (D.first α n i) (D.second α n i)
    have hk' := hk n i hi
    unfold replacement at hk'
    rw [hk',(D.degrees α n i).1] at h
    omega
  intro ε hε
  have hh := reference_lln f (D.other α) (D.fanIn α) (D.first α) (D.second α) C
    (fun n i => (D.degrees α n i).1) (fun n i => (D.degrees α n i).2) _ hover ha.le hl.1
    (tendsto_natCast_atTop_atTop.comp (D.fanIn_infty α ha))
    (by simpa using D.load α ha) hl.2 hc (both_measurable (-(1/g))) (both_boundary f ha hl.1 (-(1/g))) hε
  simpa only [field_fraction_both _ _ _ _ _ hg,jointDensity] using hh

theorem inside_outside {p : ℝ → ℕ → ℕ} {X : (α : ℝ) → Observable (p α)} {μ : ℝ → ℝ} {v : ℝ}
    (hi : ∀ α > 0, Concentrates (X α) (μ α)) (ho : Tendsto μ (𝓝[>] 0) (𝓝 v)) :
    ∀ ε > (0:ℝ), rare (fun α n => prob fun w => ε < |X α n w-v|) := by
  intro ε hε δ hδ
  filter_upwards [Metric.tendsto_nhds.mp ho (ε/2) (half_pos hε),self_mem_nhdsWithin] with α hμ (hα : 0 < α)
  filter_upwards [(hi α hα (ε/2) (half_pos hε)).eventually_lt_const hδ] with n hn
  apply lt_of_le_of_lt (prob_mono _) hn
  intro w hw
  have hd := abs_sub_le (X α n w) (μ α) v
  change |μ α-v| < ε/2 at hμ
  linarith
end
end Cue.Routing
