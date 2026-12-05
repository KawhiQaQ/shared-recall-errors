module
public import Routing.CuePower
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section

def binAvg (n : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range (n+1), (n.choose j:ℝ)*f j)/(2:ℝ)^n
def binCDF (n : ℕ) (T : ℤ) := binAvg n (fun k => if (k:ℤ)≤T then 1 else 0)

private theorem subset_groups {ι : Type*} [DecidableEq ι] (A : Finset ι) (f : ℕ → ℝ) :
    ∑ U ∈ A.powerset, f U.card = binAvg A.card f * (2:ℝ)^A.card := by
  unfold binAvg
  rw [div_mul_cancel₀ _ (by positivity),sum_powerset]
  apply sum_congr rfl
  intro k _
  simpa only [nsmul_eq_mul] using sum_powersetCard k A f

def fairPositive {n p} (b : Index n p → Bool) (Y : Patterns n p) (a : Index n p) :=
  0 < sign (b a)*bit Y a

instance {n p} (b : Index n p → Bool) (Y : Patterns n p) (a : Index n p) : Decidable (fairPositive b Y a) := Classical.propDecidable _

theorem uniform_positive {n p} (A U : Finset (Index n p)) (b : Index n p → Bool)
    (hA : ∀ a∈A, a.1≠0) (hU : U⊆A) :
    avg (fun Y : Patterns n p => if A.filter (fairPositive b Y)=U then (1:ℝ) else 0) = (1/2:ℝ)^A.card := by
  classical
  let f : Index n p → ℝ → ℝ := fun a (v : ℝ) => if ((0<sign (b a)*v) ↔ a∈U) then (1:ℝ) else 0
  have e (Y : Patterns n p) : (if A.filter (fairPositive b Y)=U then (1:ℝ) else 0) =
      ∏ a ∈ A, f a (bit Y a) := by
    rw [show (∏ a ∈ A, f a (bit Y a)) = if (∀ a∈A, fairPositive b Y a ↔ a∈U) then 1 else 0 by
      have h := (Finset.prod_boole (M₀ := ℝ) (s := A) (p := fun a => fairPositive b Y a ↔ a∈U))
      have same (a : Index n p) : f a (bit Y a)=(if (fairPositive b Y a ↔ a∈U) then (1:ℝ) else 0) := by
        by_cases hh : fairPositive b Y a ↔ a∈U <;> simp only [f,fairPositive] at * <;> simp [*]
      simp_rw [same]
      by_cases h' : ∀ a∈A, fairPositive b Y a ↔ a∈U <;> simpa [h'] using h]
    congr 1
    apply propext
    constructor
    · intro h a ha
      rw [← h,mem_filter]; simp [ha]
    · intro h
      ext a
      by_cases ha : a∈A
      · simp [ha,h a ha]
      · simp [ha,show a∉U from fun hh => ha (hU hh)]
  have h := bit_product_mean A f hA
  have each (a : Index n p) : (f a 1+f a (-1))/2=1/2 := by
    by_cases h : a∈U <;> cases v : b a <;> norm_num [f,sign,h,v]
  change _ = _ at h
  simp_rw [each] at h
  simp_rw [e]
  simpa only [avg,prod_const] using h

/-- Conditional counting law for three disjoint groups of gauged inputs. -/
theorem three_counts {n p} (A B C : Finset (Index n p)) (b : Index n p → Bool)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hA : ∀ a∈(A∪B∪C), a.1≠0) (v : ℕ → ℕ → ℕ → ℝ) :
    avg (fun Y : Patterns n p => v (A.filter (fairPositive b Y)).card (B.filter (fairPositive b Y)).card (C.filter (fairPositive b Y)).card)
      = binAvg A.card (fun i => binAvg B.card (fun j => binAvg C.card (v i j))) := by
  let H := A∪B∪C
  let W := fun (Y : Patterns n p) (S : Finset (Index n p)) => S.filter (fairPositive b Y)
  have eq (Y : Patterns n p) (U : Finset _) (hU : U∈A.powerset) (V : Finset _) (hV : V∈B.powerset) (Z : Finset _) (hZ : Z∈C.powerset) :
      W Y H=U∪V∪Z ↔ W Y A=U ∧ W Y B=V ∧ W Y C=Z := by
    simp only [mem_powerset] at *
    dsimp [H,W]
    constructor
    · intro hh
      have point (a) := Finset.ext_iff.mp hh a
      have ab' := Finset.disjoint_left.mp ab
      have ac' := Finset.disjoint_left.mp ac
      have bc' := Finset.disjoint_left.mp bc
      simp only [mem_filter,mem_union] at point
      have solve (a) := point a
      constructor
      · ext a; simp only [mem_filter]; specialize solve a; specialize ab' (a := a); specialize ac' (a := a)
        grind
      · constructor
        · ext a; simp only [mem_filter]; specialize solve a; specialize ab' (a := a); specialize bc' (a := a)
          grind
        · ext a; simp only [mem_filter]; specialize solve a; specialize ac' (a := a); specialize bc' (a := a)
          grind
    · rintro ⟨rfl,rfl,rfl⟩; simp [filter_union]
  let weight := (1/2:ℝ)^H.card
  have atom (U) (hU : U∈A.powerset) (V) (hV : V∈B.powerset) (Z) (hZ : Z∈C.powerset) :
      avg (fun Y => if W Y A=U ∧ W Y B=V ∧ W Y C=Z then (1:ℝ) else 0)=weight := by
    have h := uniform_positive H (U∪V∪Z) b hA (Finset.union_subset_union (Finset.union_subset_union (mem_powerset.mp hU) (mem_powerset.mp hV)) (mem_powerset.mp hZ))
    convert h using 2
    funext Y
    simp only [← eq Y U hU V hV Z hZ]
    rfl
  let term := fun U V Z (Y : Patterns n p) => v (Finset.card U) (Finset.card V) (Finset.card Z)*
    (if W Y A=U ∧ W Y B=V ∧ W Y C=Z then (1:ℝ) else 0)
  have expand (Y) : v (W Y A).card (W Y B).card (W Y C).card =
      ∑ U ∈ A.powerset, ∑ V ∈ B.powerset, ∑ Z ∈ C.powerset, term U V Z Y := by
    have member (S) : W Y S∈S.powerset := mem_powerset.mpr (filter_subset _ _)
    simp only [term,mul_ite,mul_one,mul_zero,ite_and]
    simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,member]
  change avg (fun Y => v (W Y A).card (W Y B).card (W Y C).card)=_
  simp_rw [expand,avg_sum]
  have cells (U) (hU : U∈A.powerset) (V) (hV : V∈B.powerset) (Z) (hZ : Z∈C.powerset) :
      avg (term U V Z)=v U.card V.card Z.card*weight := by
    dsimp [term]; rw [avg_mul,atom U hU V hV Z hZ]
  have total : (∑ U ∈ A.powerset, ∑ V ∈ B.powerset, ∑ Z ∈ C.powerset, avg (term U V Z)) =
      (∑ U ∈ A.powerset, ∑ V ∈ B.powerset, ∑ Z ∈ C.powerset, v U.card V.card Z.card)*weight := by
    simp only [sum_mul]
    exact sum_congr rfl fun U hU => sum_congr rfl fun V hV => sum_congr rfl fun Z hZ => cells U hU V hV Z hZ
  rw [total]
  have inner (i j : ℕ) := subset_groups C (v i j)
  simp_rw [inner]
  rw [show (∑ U ∈ A.powerset, ∑ V ∈ B.powerset, binAvg C.card (v U.card V.card)*(2:ℝ)^C.card) =
      (∑ U ∈ A.powerset, ∑ V ∈ B.powerset, binAvg C.card (v U.card V.card))*(2:ℝ)^C.card by simp only [sum_mul]]
  have middle (i : ℕ) := subset_groups B (fun j => binAvg C.card (v i j))
  simp_rw [middle]
  rw [← sum_mul,subset_groups A (fun i => binAvg B.card (fun j => binAvg C.card (v i j)))]
  dsimp [weight,H]
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
  rw [pow_add,pow_add,one_div,inv_pow,inv_pow,inv_pow]
  field_simp
end
end Cue.Routing
