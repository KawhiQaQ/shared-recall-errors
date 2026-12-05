module
public import Routing.CuePower
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n

def edgeSign (e : Edge n) (x : Fin n → Bool) := sign (x e.1)*sign (x e.2)

private def switch (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := Function.update x i (!(x i))
  invFun x := Function.update x i (!(x i))
  left_inv := by intro x; funext j; by_cases h : j=i <;> simp [h]
  right_inv := by intro x; funext j; by_cases h : j=i <;> simp [h]

private theorem switch_value (x : Fin n → Bool) (i j : Fin n) :
    sign (switch i x j)=(if j=i then -sign (x j) else sign (x j)) := by
  by_cases h : j=i
  · subst j; cases hx : x i <;> norm_num [sign,switch,hx]
  · simp [switch,h]

private theorem odd_zero (v : (Fin n → Bool) → ℝ) (i : Fin n)
    (odd : ∀ x, v (switch i x) = -v x) : avg v=0 := by
  have h := avg_equiv (switch i) v
  change avg (fun x => v (switch i x))=avg v at h
  simp_rw [odd] at h
  simp only [avg,sum_neg_distrib,neg_div] at h ⊢
  linarith

theorem edge_cov (e f : Edge n) (he : e.1≠e.2) (hf : f.1≠f.2) :
    avg (fun x => edgeSign e x * edgeSign f x) =
      (if f=e then 1 else 0) + (if f=e.swap then 1 else 0) := by
  have hswap : e≠e.swap := by intro eq; exact he (congrArg Prod.fst eq)
  have hsq (j : Fin n) (x : Fin n → Bool) : sign (x j)^2=1 := by rw [sq,sign_sq]
  by_cases eq : f=e
  · subst f
    simp only [ite_true,if_neg hswap,add_zero]
    convert avg_const (Ω := Fin n → Bool) (1:ℝ) using 2
    funext x
    simp [edgeSign,← sq,mul_pow,hsq]
  by_cases rev : f=e.swap
  · subst f
    simp only [if_neg eq,ite_true,zero_add]
    convert avg_const (Ω := Fin n → Bool) (1:ℝ) using 2
    funext x
    dsimp [edgeSign]
    calc
      _ = sign (x e.1)^2*sign (x e.2)^2 := by ring
      _ = 1 := by rw [hsq,hsq,one_mul]
  rw [if_neg eq,if_neg rev,zero_add]
  have lone : (e.1≠f.1 ∧ e.1≠f.2) ∨ (e.2≠f.1 ∧ e.2≠f.2) := by
    by_contra! h; apply eq
    apply Prod.ext <;> grind [Prod.ext_iff]
  rcases lone with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · apply odd_zero _ e.1
    intro x; simp [edgeSign,switch_value,Ne.symm he,Ne.symm h1,Ne.symm h2]
  · apply odd_zero _ e.2
    intro x; simp [edgeSign,switch_value,he,Ne.symm h1,Ne.symm h2]

def menuSum (S : Finset (Fin n)) (x : Fin n → Bool) := ∑ j ∈ S, sign (x j)

theorem menu_square (S : Finset (Fin n)) (x : Fin n → Bool) :
    menuSum S x ^2 - S.card = ∑ e ∈ S.offDiag, edgeSign e x := by
  have h : menuSum S x ^2 = ∑ e ∈ S ×ˢ S, edgeSign e x := by
    simp [menuSum,sq,sum_product,edgeSign,sum_mul,mul_sum,mul_comm]
  rw [h,← diag_union_offDiag,sum_union (disjoint_diag_offDiag S),sum_diag]
  simp [edgeSign,sign_sq]

theorem menus_cov (S T : Finset (Fin n)) :
    avg (fun x => (menuSum S x ^2-S.card)*(menuSum T x ^2-T.card)) =
      2*((S∩T).offDiag.card:ℝ) := by
  simp_rw [menu_square,sum_mul,mul_sum]
  rw [avg_sum]
  simp_rw [avg_sum]
  have per (e : Edge n) (he : e∈S.offDiag) :
      ∑ f ∈ T.offDiag, avg (fun x => edgeSign e x*edgeSign f x) =
      if e∈T.offDiag then (2:ℝ) else 0 := by
    have point (f : Edge n) (hf : f∈T.offDiag) := edge_cov e f (mem_offDiag.mp he).2.2 (mem_offDiag.mp hf).2.2
    rw [sum_congr rfl point,sum_add_distrib]
    have swapmem : e.swap ∈ T.offDiag ↔ e ∈ T.offDiag := by simp [mem_offDiag,and_left_comm,and_comm,and_assoc,ne_comm]
    simp [swapmem]
    split_ifs <;> norm_num
  rw [sum_congr rfl per]
  rw [← sum_filter,filter_mem_eq_inter,← offDiag_inter,sum_const,nsmul_eq_mul,mul_comm]
end
end Cue.Routing
