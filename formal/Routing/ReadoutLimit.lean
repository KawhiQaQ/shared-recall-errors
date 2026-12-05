module
public import Routing.Terminal
@[expose] public section
namespace Cue.Routing
open Finset Filter Real
open scoped Topology
noncomputable section

abbrev Run (D : Designs) := (α : ℝ) × Sample (D.other α)

def ordered (D : Designs) : Filter (Run D) where
  sets := {A | rare fun α n => prob fun w => (⟨α,n,w⟩ : Run D) ∉ A}
  univ_sets := by intro δ hδ; simp [prob,hδ]
  sets_of_superset := by
    intro A B h hAB δ hδ
    filter_upwards [h δ hδ] with α hα
    filter_upwards [hα] with n hn
    exact (prob_mono (fun _ b a => b (hAB a))).trans_lt hn
  inter_sets := by
    intro A B hA hB δ hδ
    filter_upwards [(rare_add hA hB) δ hδ] with α hα
    filter_upwards [hα] with n hn
    exact ((prob_mono fun _ h => not_and_or.mp h).trans (prob_or _ _)).trans_lt hn

theorem ordered_iff {D : Designs} {P : Run D → Prop} : (∀ᶠ r in ordered D, P r) ↔
    rare (fun α n => prob fun w => ¬P ⟨α,n,w⟩) := Iff.rfl

theorem ordered_from_typical {D : Designs} {P : Run D → Prop}
    (h : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ s in typical (D.other α), P ⟨α,s⟩) : ∀ᶠ r in ordered D, P r := by
  apply ordered_iff.mpr
  exact rare_from_typical (p := D.other) (P := fun α s => ¬P ⟨α,s⟩) (by simpa only [not_not] using h)

theorem flag_sites {n} (y s t : Spins n) : defects s t =
    ((defects y s \ defects y t) ∪ (defects y t \ defects y s)) := by
  ext i
  simp only [defects,mem_filter,mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff]
  cases s i <;> cases t i <;> cases y i <;> decide

theorem flag_rate {n} (y s t : Spins n) : distanceRate s t =
    2*((((defects y s).card:ℝ)+(defects y t).card)/(2*n))*(1-share (defects y s) (defects y t)) := by
  let A := defects y s
  let B := defects y t
  have sumA := card_sdiff_add_card_inter A B
  have sumB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at sumB
  have dis : Disjoint (A \ B) (B \ A) := by apply Finset.disjoint_left.mpr; intro i hi hj; exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have eq : ((defects s t).card:ℝ)+2*(A ∩ B).card=A.card+B.card := by
    rw [flag_sites y s t,card_union_of_disjoint dis]
    exact_mod_cast (show (A \ B).card+(B \ A).card+2*(A ∩ B).card=A.card+B.card by omega)
  have h := congrArg (fun v : ℝ => 2*v) (silent_rate A B)
  change (2*(((A ∩ B).card:ℝ)/n)) = _ at h
  unfold distanceRate
  change _ = 2*(((A.card:ℝ)+B.card)/(2*n))*(1-share A B)
  have h' := congrArg (fun x : ℝ => x/n) eq
  simp only [add_div,mul_div_assoc] at h'
  linear_combination h' - h

def silentCount {n} (y s t : Spins n) := ((defects y s ∩ defects y t).card:ℝ)

theorem relative_silent {n} (A B : Finset (Fin n)) {Q e : ℝ} (hq : 0<Q)
    (ha : |(A.card:ℝ)/(n*Q)-1|≤e) (hb : |(B.card:ℝ)/(n*Q)-1|≤e) :
    |((A ∩ B).card:ℝ)/(n*Q)-share A B| ≤ e := by
  let N := (n:ℝ)*Q
  let v := ((A.card:ℝ)/N+B.card/N)/2
  have id : ((A ∩ B).card:ℝ)/N = v*share A B := by
    have h := congrArg (fun x : ℝ => x/Q) (silent_rate A B)
    change ((A ∩ B).card:ℝ)/n/Q=_ at h
    rw [div_div] at h
    apply h.trans
    dsimp [v,N]
    ring
  have v1 : |v-1|≤e := by
    obtain ⟨ha1,ha2⟩ := abs_le.mp ha
    obtain ⟨hb1,hb2⟩ := abs_le.mp hb
    dsimp [v,N]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ub : share A B ≤ 1 := by
    unfold share
    apply div_le_one_of_le₀ _ (by positivity)
    have hA : ((A ∩ B).card:ℝ)≤A.card := by exact_mod_cast Finset.card_le_card (inter_subset_left : A ∩ B ⊆ A)
    have hB : ((A ∩ B).card:ℝ)≤B.card := by exact_mod_cast Finset.card_le_card (inter_subset_right : A ∩ B ⊆ B)
    linarith
  have nonneg : 0 ≤ share A B := by unfold share; positivity
  change |((A ∩ B).card:ℝ)/N-share A B| ≤ e
  rw [id,← sub_one_mul,abs_mul,abs_of_nonneg nonneg]
  exact (mul_le_of_le_one_right (abs_nonneg _) ub).trans v1

def SilentAt (D : Designs) (f : Family) (g : ℝ) (unit : ℝ → ℝ) (v : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ r in ordered D, ∀ s t,
    member f r.2.2 (D.first r.1 r.2.1) g s → member f r.2.2 (D.second r.1 r.2.1) g t →
    |silentCount (target r.2.2) s t/(r.2.1*unit r.1)-v| ≤ ε

theorem density_event (D : Designs) {f g} (hg : allowed f g) {e : ℝ} (he : 0<e) :
    ∀ᶠ r in ordered D, ∀ s, member f r.2.2 (D.first r.1 r.2.1) g s →
    |((defects (reference f r.2.2) s).card:ℝ)/(r.2.1*q r.1 g f)-1| ≤ e := by
  apply ordered_iff.mpr
  intro δ hδ
  filter_upwards [(site_law D hg e he) δ hδ] with α h
  filter_upwards [h] with n hn
  apply lt_of_le_of_lt _ hn
  apply prob_mono
  intro w fail
  push_neg at fail
  obtain ⟨s,hm,b⟩ := fail
  exact ⟨s,hm,Or.inr b⟩

theorem target_silent (D : Designs) {f g v} (hg : allowed f g) (ht : f≠.fromRival)
    (h : RetentionAt D f g v) : SilentAt D f g (fun α => q α g f) v := by
  intro ε hε
  let e := ε/2
  have he : 0<e := half_pos hε
  have ret : ∀ᶠ r in ordered D, ∀ s t, member f r.2.2 (D.first r.1 r.2.1) g s → member f r.2.2 (D.second r.1 r.2.1) g t →
      |share (defects (reference f r.2.2) s) (defects (reference f r.2.2) t)-v|≤e := by
    apply ordered_iff.mpr
    simpa only [not_forall,not_le,exists_prop,exists_and_left] using h e he
  have snd := density_event D.swap hg he
  filter_upwards [density_event D hg he,snd,ret] with r first second hr s t hs ht'
  have id : reference f r.2.2=target r.2.2 := by cases f <;> simp_all [reference]
  have lim := relative_silent _ _ (q_pos r.1 g f) (first s hs) (second t ht')
  have hret := hr s t hs ht'
  change |((defects (reference f r.2.2) s ∩ defects (reference f r.2.2) t).card:ℝ)/_ - share (defects (reference f r.2.2) s) (defects (reference f r.2.2) t)| ≤ e at lim
  simp only [id] at lim hret
  exact (abs_sub_le _ (share (defects (target r.2.2) s) (defects (target r.2.2) t)) _).trans
    ((add_le_add lim hret).trans (by dsimp [e]; linarith))

theorem rival_silent (D : Designs) {g} (hg : allowed .fromRival g) :
    SilentAt D .fromRival g (fun _ => 1) (1/2) := by
  intro ε hε
  apply ordered_from_typical
  have hR := (radius_zero (exponent_pos hg)).eventually_lt_const (show 0<ε/4 by positivity)
  filter_upwards [rival_coarse D hg,rival_coarse D.swap hg,hR] with α hS hT hr
  have sep := Metric.tendsto_nhds.mp (concentrate_iff.mp (separation (D.other α))) (ε/2) (half_pos hε)
  filter_upwards [hS,hT,sep,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with r hl hm hsep hn s t hs ht
  let w := r.2
  have ds := hl s hs
  have dt := hm t ht
  have h := div_le_div_of_nonneg_right (rival_silent_difference (target w) (rival w) s t) (Nat.cast_nonneg r.1 : (0:ℝ)≤(r.1:ℝ))
  have hn' : 0 < (r.1:ℝ) := Nat.cast_pos.mpr hn
  have sep' : |((defects (target w) (rival w)).card:ℝ)/r.1-1/2| < ε/2 := by
    have eq : defects (target w) (rival w)=defects (rival w) (target w) := by ext i; simp [defects,ne_comm]
    rw [eq]; exact hsep
  rw [← abs_of_pos hn',← abs_div,abs_of_pos hn',sub_div,add_div] at h
  have sum := abs_sub_le (silentCount (target w) s t/r.1) (((defects (target w) (rival w)).card:ℝ)/r.1) (1/2)
  change |silentCount _ _ _/(_*1)-1/2|≤ε
  rw [mul_one]
  change |silentCount (target w) s t/r.1-((defects (target w) (rival w)).card:ℝ)/r.1| ≤ _ at h
  have ds' : ((defects (rival w) s).card:ℝ)/r.1 ≤ _ := (div_le_iff₀ hn').2 ds
  have dt' : ((defects (rival w) t).card:ℝ)/r.1 ≤ _ := (div_le_iff₀ hn').2 dt
  exact sum.trans (by linarith only [h,sep',ds',dt',hr])
end
end Cue.Routing
