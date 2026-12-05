module
public import Routing.DesignLimit
@[expose] public section
namespace Cue.Routing
open Finset Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

def normalizedPair (D : Designs) (f : Family) (g α : ℝ) : Observable (D.other α) :=
  fun n w => ((commonSites f w (D.first α n) (D.second α n) g).card:ℝ)/(n*q α g f)

theorem scale_counts {p : ℕ → ℕ} (a : (n : ℕ) → Disorder n (p n) → ℝ) {x q' : ℝ}
    (h : Concentrates (fun n w => a n w/n) x) :
    Concentrates (fun n w => a n w/(n*q')) (x/q') := by
  simpa only [div_eq_mul_inv,mul_inv_rev,mul_comm (q'⁻¹),mul_assoc] using
    h.mul (Concentrates.deterministic (p := p) (tendsto_const_nhds (x := q'⁻¹)))

theorem common_predicted (D : Designs) (f : Family) {g : ℝ} (hg : allowed f g) (C : CommonChange D) {v : ℝ}
    (h : Tendsto (fun α => routeComponent (coeff g f) α (C.delta α)) (𝓝[>] 0) (𝓝 v)) :
    PredPairLaw D f g v := by
  let U := fun n => (univ : Finset (Fin n))
  have size : Tendsto (fun n => ((U n).card:ℝ)) atTop atTop := by simpa [U] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : ∀ α > 0, C.delta α ∈ Icc (0:ℝ) 1 := fun α ha =>
    (design_overlap D ha U (C.k α) (fun n i _ => C.uniform α n i) size (C.inside α ha)).1
  apply inside_outside (X := normalizedPair D f g)
    (μ := fun α => jointDensity α (C.delta α) g f/q α g f) _ (branch_scale hg (by filter_upwards [self_mem_nhdsWithin] with α hα; exact hd α hα) h)
  intro α ha
  apply scale_counts
  simpa [U] using class_joint D f (allowed_pos hg) ha U (C.k α) (fun n i _ => C.uniform α n i) size (C.inside α ha)

theorem routing_given_sites (hs : ∀ D f g, allowed f g → SiteLaw D f g) : RoutingTheorem := by
  intro D f g hg C
  have hb := coeff_pos hg
  constructor
  · intro c _ hc
    have hv := kernel_mem_unit (c := c) hb.le
    exact endpoints_of_reference hv.1 hv.2 (hs D f g hg) (hs D.swap f g hg)
      (common_predicted D f hg C (gaussian_routing_finite hb hc))
  · intro hc
    have size : Tendsto (fun n => ((univ : Finset (Fin n)).card:ℝ)) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    have hd : ∀ᶠ α in 𝓝[>] (0:ℝ), C.delta α ∈ Icc (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with α (ha : 0 < α)
      exact (design_overlap D ha _ _ (fun n i _ => C.uniform α n i) size (C.inside α ha)).1
    exact endpoints_of_reference le_rfl zero_le_one (hs D f g hg) (hs D.swap f g hg)
      (common_predicted D f hg C (gaussian_routing_infinite hb hd hc))

def classRows {m} {D : Designs} (C : Classes D m) (α : ℝ) (j : Fin m) (n : ℕ) :=
  univ.filter fun i => C.group α n i=j

theorem class_size {m} {D : Designs} (C : Classes D m) {α : ℝ} (ha : 0 < α) (j : Fin m) :
    Tendsto (fun n => ((classRows C α j n).card:ℝ)) atTop atTop := by
  have hh := (C.proportions α ha j).pos_mul_atTop (C.weight_pos j) (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change _/(n:ℝ)*n=_
  rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  rfl

theorem counts_partition {n m : ℕ} (G : Fin n → Fin m) (A : Finset (Fin n)) :
    (A.card:ℝ) = ∑ j : Fin m, (((univ.filter fun i => G i=j) ∩ A).card:ℝ) := by
  have e (j : Fin m) : ((univ.filter fun i => G i=j) ∩ A) = A.filter fun i => G i=j := by ext; simp [and_comm]
  simp_rw [e,← Nat.cast_sum]
  exact_mod_cast card_eq_sum_card_fiberwise (s := A) (t := univ) (f := G) (fun _ _ => mem_univ _)

theorem grouped_inner {m} {D : Designs} (C : Classes D m) (f : Family) {g α : ℝ} (hg : allowed f g) (ha : 0 < α) :
    Concentrates (normalizedPair D f g α)
      (∑ j, C.weight j*(jointDensity α (C.delta j α) g f/q α g f)) := by
  let A := fun n (w : Disorder n (D.other α n)) => commonSites f w (D.first α n) (D.second α n) g
  let G := classRows C α
  have per (j : Fin m) : Concentrates (p := D.other α)
      (fun n w => ((G j n ∩ A n w).card:ℝ)/(n*q α g f))
      (C.weight j*(jointDensity α (C.delta j α) g f/q α g f)) := by
    have h := class_joint D f (allowed_pos hg) ha (G j) (C.k j α)
      (fun n i hi => by simpa only [(mem_filter.mp hi).2] using C.uniform α n i)
      (class_size C ha j) (C.inside α ha j)
    have mul := (Concentrates.deterministic (p := D.other α) (C.proportions α ha j)).mul h
    rw [← mul_div_assoc]
    apply scale_counts
    convert mul using 1
    funext n w
    change _ / (n:ℝ) = ((G j n).card:ℝ)/n*(((G j n ∩ A n w).card:ℝ)/(G j n).card)
    by_cases empty : G j n=∅
    · simp [empty]
    · field_simp [show ((G j n).card:ℝ) ≠ 0 by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr empty)]
  have hh := Concentrates.finset_sum univ (fun j _ => per j)
  convert hh using 1
  funext n w
  change (↑(A n w).card:ℝ)/_ = _
  rw [counts_partition (C.group α n) (A n w),sum_div]
  rfl

theorem allocation_given_sites (hs : ∀ D f g, allowed f g → SiteLaw D f g) : AllocationTheorem := by
  intro m D f g hg C
  let v := ∑ j, C.weight j*kernel (coeff g f) (C.limit j)
  have hb := coeff_pos hg
  have hh : Tendsto (fun α => ∑ j, C.weight j*(jointDensity α (C.delta j α) g f/q α g f)) (𝓝[>] 0) (𝓝 v) := by
    apply tendsto_finsetSum
    intro j _
    apply Filter.Tendsto.const_mul
    apply branch_scale hg _ (gaussian_routing_finite hb (C.outside j))
    filter_upwards [self_mem_nhdsWithin] with α (ha : 0 < α)
    exact (design_overlap D ha (classRows C α j) (C.k j α)
      (fun n i hi => by simpa only [(mem_filter.mp hi).2] using C.uniform α n i)
      (class_size C ha j) (C.inside α ha j)).1
  have hp : PredPairLaw D f g v := inside_outside (X := normalizedPair D f g)
    (fun _ h => grouped_inner C f hg h) hh
  have h0 : 0 ≤ v := sum_nonneg fun j _ => mul_nonneg (C.weight_pos j).le (kernel_mem_unit hb.le).1
  have h1 : v ≤ 1 := by
    rw [← C.weight_sum]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (C.weight_pos j).le (kernel_mem_unit hb.le).2
  exact ⟨endpoints_of_reference h0 h1 (hs D f g hg) (hs D.swap f g hg) hp,allocation_comparison hg C⟩
end
end Cue.Routing
