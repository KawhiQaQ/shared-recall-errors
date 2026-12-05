module
public import Routing.Statements
public import Routing.Mills
@[expose] public section
namespace Cue.Routing
open Finset Filter
open scoped Topology
noncomputable section

/-- Swap the two layouts while keeping the same realization of the disorder. -/
def Designs.swap (D : Designs) : Designs := { D with
  first := D.second
  second := D.first
  degrees := fun a n i => ⟨(D.degrees a n i).2,(D.degrees a n i).1⟩}

theorem q_pos (α g : ℝ) (f : Family) : 0 < q α g f := by
  cases f with
  | ground | allStable => apply tail_pos
  | fromRival => exact div_pos (add_pos (tail_pos _) (tail_pos _)) (by norm_num)

theorem prob_mono {n p} {A B : Disorder n p → Prop} (h : ∀ w, A w → B w) : prob A ≤ prob B := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  gcongr
  apply h

theorem prob_or {n p} (A B : Disorder n p → Prop) : prob (fun w => A w ∨ B w) ≤ prob A+prob B := by
  classical
  unfold prob
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans (card_le_card (t := (univ.filter A) ∪ (univ.filter B)) _) (card_union_le _ _)
  intro w hw
  have hh : A w ∨ B w := (@mem_filter _ (fun v => A v ∨ B v) (fun v => Classical.propDecidable _) univ w).mp hw |>.2
  exact mem_union.mpr (hh.imp (fun ha => mem_filter.mpr ⟨mem_univ _,ha⟩) (fun hb => mem_filter.mpr ⟨mem_univ _,hb⟩))

theorem rare_add {f g : ℝ → ℕ → ℝ} (hf : rare f) (hg : rare g) : rare (fun a n => f a n+g a n) := by
  intro δ hδ
  have hp : 0 < δ/2 := half_pos hδ
  filter_upwards [hf _ hp, hg _ hp] with a ha hb
  filter_upwards [ha,hb] with n h₁ h₂
  linarith

theorem card_inter_deviation {n} (A B C D : Finset (Fin n)) :
    |((A ∩ B).card:ℝ) - (C ∩ D).card| ≤ symCount A C + symCount B D := by
  have one (X Y U V : Finset (Fin n)) :
      ((X ∩ Y).card:ℝ) ≤ (U ∩ V).card + symCount X U + symCount Y V := by
    have h₁ := card_le_card_sdiff_add_card (s := X ∩ Y) (t := U ∩ V)
    have h₂ := card_le_card (Cue.intersection_transfer X Y U V)
    have h₃ := card_union_le (X \ U) (Y \ V)
    have h₄ := card_le_card (subset_union_left (s₁ := X \ U) (s₂ := U \ X))
    have h₅ := card_le_card (subset_union_left (s₁ := Y \ V) (s₂ := V \ Y))
    unfold symCount
    exact_mod_cast (by omega : (X ∩ Y).card ≤ (U ∩ V).card + (((X \ U) ∪ (U \ X)).card) +
        (((Y \ V) ∪ (V \ Y)).card))
  have h₁ := one A B C D
  have h₂ := one C D A B
  have sw (X Y : Finset (Fin n)) : symCount X Y = symCount Y X := by simp [symCount,union_comm]
  rw [sw C A,sw D B] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Deterministic finite bridge. All four sets may depend on the entire sample. -/
theorem dice_transfer {n} (A B C D : Finset (Fin n)) {N x e : ℝ} (hN : 0 < N)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (he : e ≤ 1/2)
    (hA : |(A.card:ℝ)/N-1| ≤ e) (hB : |(B.card:ℝ)/N-1| ≤ e)
    (hC : symCount A C/N ≤ e) (hD : symCount B D/N ≤ e)
    (hP : |((C ∩ D).card:ℝ)/N-x| ≤ e) :
    |share A B-x| ≤ 8*e := by
  let a := (A.card:ℝ)/N
  let b := (B.card:ℝ)/N
  let c := ((A ∩ B).card:ℝ)/N
  have hi := (div_le_div_iff_of_pos_right hN).2 (card_inter_deviation A B C D)
  rw [← abs_of_pos hN, ← abs_div] at hi
  rw [abs_of_pos hN,sub_div,add_div] at hi
  have hc : |c-x| ≤ 3*e := by
    change |((A ∩ B).card:ℝ)/N-x| ≤ _
    calc
      _ ≤ |((A ∩ B).card:ℝ)/N-(C ∩ D).card/N| + |((C ∩ D).card:ℝ)/N-x| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  change |a-1| ≤ e at hA
  change |b-1| ≤ e at hB
  obtain ⟨hal,hau⟩ := abs_le.mp hA
  obtain ⟨hbl,hbu⟩ := abs_le.mp hB
  have hab : 1 ≤ a+b := by linarith
  have hab0 : 0 < a+b := by linarith
  have hratio : share A B = 2*c/(a+b) := by
    dsimp [share,a,b,c]
    rw [← add_div]
    field_simp
  have hsum : |(a+b)-2| ≤ 2*e := abs_le.mpr ⟨by linarith,by linarith⟩
  have epos : 0 ≤ e := (abs_nonneg _).trans hA
  rw [hratio, div_sub' hab0.ne', abs_div, abs_of_pos hab0]
  apply (div_le_iff₀ hab0).mpr
  calc
    _ = |2*(c-x)-x*((a+b)-2)| := by congr 1; ring
    _ ≤ |2*(c-x)| + |x*((a+b)-2)| := abs_sub _ _
    _ ≤ 2*(3*e)+1*(2*e) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add (by gcongr) (mul_le_mul hx1 hsum (abs_nonneg _) (by norm_num))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hab epos]

def PredPairLaw (D : Designs) (f : Family) (g x : ℝ) : Prop :=
  ∀ ε > (0:ℝ), rare fun α n => @prob n (D.other α n) fun w =>
    let A := predicted (reference f w) w (D.first α n) g
    let B := predicted (reference f w) w (D.second α n) g
    |((A ∩ B).card:ℝ)/(n*q α g f)-x| > ε

theorem endpoints_of_reference {D : Designs} {f : Family} {g x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hS : SiteLaw D f g) (hT : SiteLaw D.swap f g) (hpair : PredPairLaw D f g x) :
    RetentionAt D f g x := by
  classical
  intro ε hε
  let e := min (ε/10) (1/4:ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hu : e ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hε' : 8*e ≤ ε := by have h : e ≤ ε/10 := min_le_left _ _; linarith
  have small := rare_add (rare_add (hS e he) (hT e he)) (hpair e he)
  intro δ hδ
  filter_upwards [small δ hδ] with α hα
  filter_upwards [hα,eventually_gt_atTop (0:ℕ)] with n hn hpos
  have hN : 0 < (n:ℝ)*q α g f := mul_pos (by exact_mod_cast hpos) (q_pos _ _ _)
  apply lt_of_le_of_lt _ hn
  let bad (M : Mask n) (w : Disorder n (D.other α n)) := ∃ s, member f w M g s ∧
    (symCount (defects (reference f w) s) (predicted (reference f w) w M g) / (n*q α g f) > e ∨
      |((defects (reference f w) s).card:ℝ)/(n*q α g f)-1| > e)
  let A := bad (D.first α n)
  let B := bad (D.second α n)
  let C := fun (w : Disorder n (D.other α n)) =>
    |(((predicted (reference f w) w (D.first α n) g ∩
      predicted (reference f w) w (D.second α n) g).card):ℝ)/(n*q α g f)-x| > e
  calc
    _ ≤ prob (fun w => (A w ∨ B w) ∨ C w) := by
      apply prob_mono
      rintro w ⟨s,t,hs,ht,hfail⟩
      by_contra! h
      obtain ⟨⟨ha,hb⟩,hc⟩ := h
      have good (M : Mask n) (v : Spins n) (hm : member f w M g v) (ok : ¬bad M w) :
          symCount (defects (reference f w) v) (predicted (reference f w) w M g) / (n*q α g f) ≤ e ∧
          |((defects (reference f w) v).card:ℝ)/(n*q α g f)-1| ≤ e := by
        apply And.intro <;> by_contra! qh
        · exact ok ⟨v,hm,Or.inl qh⟩
        · exact ok ⟨v,hm,Or.inr qh⟩
      obtain ⟨h1,h2⟩ := good _ s hs ha
      obtain ⟨h3,h4⟩ := good _ t ht hb
      exact (not_lt_of_ge ((dice_transfer _ _ _ _ hN hx hx1 hu h2 h4 h1 h3 (le_of_not_gt hc)).trans hε')) hfail
    _ ≤ _ := (prob_or _ _).trans (add_le_add (prob_or A B) (le_refl (prob C)))

end
end Cue.Routing
