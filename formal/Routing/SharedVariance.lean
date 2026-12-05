module
public import Routing.MenuOverlap
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section

def conditionalPower {n p} (S : Mask n) (Y : Patterns n p) :=
  avg (fun i => ∑ m ∈ Finset.univ.erase (0:Fin (p+2)), (menuSum (S i) (columnGauge Y m)/(S i).card)^2)

theorem menu_mean {n} (S : Finset (Fin n)) :
    avg (fun x => menuSum S x ^2)=(S.card:ℝ) := by
  simpa only [menuSum,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using sign_partial_variance (fun _ : Fin n => (1:ℝ)) S

private theorem ratio_simplify (m d n v : ℝ) (hm : 0 < m) (hd : 0 < d) (hn : 0 < n) :
    ((n*d^2)⁻¹)^2*(m*(2*v))/(m/d)^2 = 2*v/(m*n^2*d^2) := by field_simp

set_option maxHeartbeats 400000 in
theorem shared_variance {n p d : ℕ} (S : Mask n) (hn : 0 < n) (hd : 0 < d) (deg : ∀ i, (S i).card=d) :
    let a := ((p+1:ℕ):ℝ)/d
    avg (conditionalPower (p := p) S)=a ∧
    avg (fun Y : Patterns n p => (conditionalPower S Y-a)^2)/a^2 =
      2*(∑ i, ∑ j, (((S i∩S j).card:ℝ)*((S i∩S j).card-1))) / ((p+1:ℕ)*((n:ℝ)^2)*((d:ℝ)^2)) := by
  let U := Finset.univ.erase (0:Fin (p+2))
  let L := fun (x : Fin n → Bool) => ∑ i, (menuSum (S i) x ^2-d)
  let B := fun (Y : Fin (p+2) → Fin n → Bool) => ∑ m ∈ U, L (Y m)
  let a := ((p+1:ℕ):ℝ)/d
  let scale := ((n:ℝ)*d^2)⁻¹
  letI : NeZero n := ⟨hn.ne'⟩
  have card : U.card=p+1 := by simp [U]
  have hscale (Y : Patterns n p) : conditionalPower S Y-a=scale*B (columnGauge Y) := by
    simp only [conditionalPower,deg,avg,Fintype.card_fin,div_pow,← sum_div]
    dsimp [a,scale,B,L]
    rw [sum_comm (s := U)]
    simp only [sum_sub_distrib,sum_const,card,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    field_simp
    ring
  have hmean : avg L=0 := by
    unfold L
    rw [avg_sum]
    simp only [avg_sub,avg_const,menu_mean,deg,sub_self,sum_const_zero]
  have hB : avg B=0 := by
    unfold B
    rw [avg_sum]
    simp only [avg_coordinate,hmean,sum_const_zero]
  have hL : avg (fun x => L x ^2) = 2*(∑ i, ∑ j, (((S i∩S j).card:ℝ)*((S i∩S j).card-1))) := by
    simp only [L,sq,sum_mul,mul_sum,avg_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have h := menus_cov (S j) (S i)
    simp only [deg,inter_comm (S j) (S i)] at h
    have cardEq (A : Finset (Fin n)) : (A.offDiag.card:ℝ)=(A.card:ℝ)*(A.card-1) := by
      rw [offDiag_card,Nat.cast_sub (by nlinarith : A.card≤A.card*A.card),Nat.cast_mul]
      ring
    rw [cardEq] at h
    simpa only [sq] using h
  have hvar := coordinate_variance U (fun _ => L) (fun _ _ => hmean)
  change avg (fun Y => B Y^2) = _ at hvar
  rw [sum_const,card,nsmul_eq_mul,hL] at hvar
  have m : avg (fun Y : Patterns n p => conditionalPower S Y-a)=0 := by
    simp_rw [hscale]
    rw [avg_mul,show (fun Y => B (columnGauge Y))=B ∘ columnGauge from rfl,avg_equiv,hB,mul_zero]
  constructor
  · rw [avg_sub,avg_const] at m
    linarith
  · change avg (fun Y : Patterns n p => (conditionalPower S Y-a)^2)/a^2=_
    have square (Y : Patterns n p) : (conditionalPower S Y-a)^2=scale^2*(B (columnGauge Y))^2 := by rw [hscale,mul_pow]
    rw [show (fun Y : Patterns n p => (conditionalPower S Y-a)^2) = (fun Y => scale^2*(B (columnGauge Y))^2) from funext square]
    rw [avg_mul,show (fun Y => B (columnGauge Y)^2)=(fun X => B X^2) ∘ columnGauge from rfl,avg_equiv,hvar]
    apply ratio_simplify <;> positivity
end
end Cue.Routing
