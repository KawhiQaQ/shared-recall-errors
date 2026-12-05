module
public import Routing.SharedVariance
public import Routing.PhysicalTypical
@[expose] public section
namespace Cue.Routing
open Finset Filter
open scoped Topology
noncomputable section

def recurrentAt {n p} (w : Disorder n p) (i : Fin n) :=
  sign (target w i)*Cue.applyK (feedback w) (values (target w)) i-feedback w i i

def cueAt {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (i : Fin n) :=
  g*sign (target w i)*field w S i

def star {n} (i : Fin n) (x : Fin n → Bool) :=
  ∑ j ∈ univ.erase i, sign (x i)*sign (x j)

theorem rec_split {n p} (w : Disorder n p) (i : Fin n) :
    recurrentAt w i-((n:ℝ)-1)/n = (n:ℝ)⁻¹*
      ∑ m ∈ univ.erase (0:Fin (p+2)), star i (columnGauge w.1 m) := by
  let E := (univ : Finset (Fin n)).erase i
  let U := (univ : Finset (Fin (p+2))).erase 0
  let z := fun j => sign (w.1 j 0)
  have hz (j) : z j*z j=1 := sign_sq _
  have e (j : Fin n) : z i*(feedback w i j*z j)=(n:ℝ)⁻¹*(1+∑ m ∈ U, sign (columnGauge w.1 m i)*sign (columnGauge w.1 m j)) := by
    have each (m) (hm : m∈U) : sign (columnGauge w.1 m i)*sign (columnGauge w.1 m j)=
        z i*(sign (w.1 i m)*sign (w.1 j m))*z j := by
      rw [columnGauge_bit _ (mem_erase.mp hm).1,columnGauge_bit _ (mem_erase.mp hm).1]
      dsimp [bit,z]; ring
    rw [sum_congr rfl each]
    unfold feedback
    rw [← sum_erase_add _ _ (mem_univ (0:Fin (p+2))),← sum_mul,← mul_sum]
    change _ = _*(1+z i*(∑ m ∈ U, _)*z j)
    dsimp only [z] at *
    ring_nf
    simp only [sq,sign_sq,mul_one,one_mul,U]
    ring
  have diag : z i*(feedback w i i*z i)=feedback w i i := by rw [mul_left_comm,← mul_assoc]; simp [mul_assoc,hz]
  have ec : (E.card:ℝ)=(n:ℝ)-1 := by simp [E,Nat.cast_sub (Fin.pos i)]
  change z i*(∑ j, feedback w i j*z j)-_ - _ = _
  rw [mul_sum,← sum_erase_add _ _ (mem_univ i),diag,add_sub_cancel_right,sum_congr rfl (fun j _ => e j),
    ← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  change (n:ℝ)⁻¹*((E.card:ℝ)+∑ j ∈ E, ∑ m ∈ U, _) - _ = _
  rw [ec,sum_comm]
  dsimp [star,E,U]
  ring

theorem star_moments {n} (i : Fin n) : avg (star i)=0 ∧ avg (fun x => star i x^2)=(n:ℝ)-1 := by
  let E := (univ : Finset (Fin n)).erase i
  constructor
  · unfold star
    rw [avg_sum]
    apply sum_eq_zero
    intro j hj
    simpa only [sign_mean,mul_zero] using avg_two_coordinates (Ne.symm (mem_erase.mp hj).1) sign sign
  · have eq (x : Fin n → Bool) : star i x^2=menuSum E x^2 := by
      change (∑ j ∈ E, sign (x i)*sign (x j))^2=_
      rw [← mul_sum,mul_pow,show sign (x i)^2=1 by rw [sq,sign_sq],one_mul]
      rfl
    simp_rw [eq]
    rw [menu_mean]
    simp [E,Nat.cast_sub (Fin.pos i)]

theorem recurrent_moments {n p} (i : Fin n) :
    let μ := ((n:ℝ)-1)/n
    avg (fun w : Disorder n p => recurrentAt w i)=μ ∧
    avg (fun w : Disorder n p => (recurrentAt w i-μ)^2) = ((p+1:ℕ):ℝ)*((n:ℝ)-1)/n^2 := by
  let U := (univ : Finset (Fin (p+2))).erase 0
  let V := fun (x : Fin (p+2) → Fin n → Bool) => ∑ m ∈ U, star i (x m)
  have mean : avg V=0 := by dsimp [V]; rw [avg_sum]; simp only [avg_coordinate,(star_moments i).1,sum_const_zero]
  have var := coordinate_variance U (fun _ => star i) (fun _ _ => (star_moments i).1)
  change avg (fun x => V x^2)=_ at var
  simp only [(star_moments i).2,sum_const,nsmul_eq_mul] at var
  have card : U.card=p+1 := by simp [U]
  rw [card] at var
  let μ := ((n:ℝ)-1)/n
  have e (w : Disorder n p) : recurrentAt w i-μ=(n:ℝ)⁻¹*V (columnGauge w.1) := rec_split w i
  have m : avg (fun w : Disorder n p => recurrentAt w i-μ)=0 := by
    simp_rw [e,avg_product (fun w : Disorder n p => (n:ℝ)⁻¹*V (columnGauge w.1))]
    have h := avg_equiv (columnGauge (n := n) (p := p)) V
    change avg (fun Y => V (columnGauge Y))=avg V at h
    simp only [avg_mul,h,mean,mul_zero,avg_const]
  constructor
  · rw [avg_sub,avg_const] at m; linarith
  · change avg (fun w : Disorder n p => (recurrentAt w i-μ)^2)=_
    simp_rw [e,mul_pow]
    rw [avg_product]
    have h := avg_equiv (columnGauge (n := n) (p := p)) (fun x => V x^2)
    change avg (fun Y => V (columnGauge Y)^2)=_ at h
    simp only [avg_mul,h,var,avg_const]
    ring

theorem stored_variances {n p d} (S : Mask n) (i : Fin n) (g : ℝ) (hs : (S i).card=d) (hd : 0<d) :
    let μ := ((n:ℝ)-1)/n
    avg (fun w : Disorder n p => cueAt w S g i)=g ∧
    avg (fun w : Disorder n p => (cueAt w S g i-g)^2) = g^2*((p+1:ℕ):ℝ)/d ∧
    avg (fun w : Disorder n p => (recurrentAt w i-μ)*(cueAt w S g i-g))=0 := by
  let A := S i
  let N := fun (X : Patterns n p) Y => rawNoise X i A Y
  let c := fun X : Patterns n p => g*sign (X i 0)/d
  have e (X Y : Patterns n p) : cueAt (X,Y) S g i-g=c X*N X Y := by
    unfold cueAt
    rw [field_split _ _ _ _ (card_pos.mp (hs ▸ hd)),hs]
    dsimp only [target,c,N,A]
    have h := sign_sq (X i 0)
    linear_combination (norm := ring_nf) g*h
  have mean (X : Patterns n p) : avg (N X)=0 := rawNoise_centered _ _ _
  have var (X : Patterns n p) : avg (fun Y => (N X Y)^2) = ((p+1:ℕ):ℝ)*d := by
    simpa only [N,A,sq,inter_self,hs,avg,inputMean] using rawNoise_covariance X i (S i) (S i)
  have prod (v : Disorder n p → ℝ) : avg v=avg (fun X => avg (fun Y => v (X,Y))) := (avg_product v).trans (avg_exchange _)
  have m : avg (fun w : Disorder n p => cueAt w S g i-g)=0 := by
    rw [prod]; simp only [e,avg_mul,mean,mul_zero,avg_const]
  have v (X : Patterns n p) : (c X)^2*(((p+1:ℕ):ℝ)*d) = g^2*((p+1:ℕ):ℝ)/d := by
    dsimp [c]; rw [div_pow,mul_pow,show sign (X i 0)^2=1 by rw [sq,sign_sq],mul_one]
    field_simp
  refine ⟨by rw [avg_sub,avg_const] at m; linarith,?_,?_⟩
  · rw [prod]; simp only [e,mul_pow,avg_mul,var,v,avg_const]
  · rw [prod]
    have recur (X Y : Patterns n p) : recurrentAt (X,Y) i=recurrentAt (X,X) i := rfl
    simp only [e,recur,avg_mul,mean,mul_zero,avg_const]
end
end Cue.Routing
