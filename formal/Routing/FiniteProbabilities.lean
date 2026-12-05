module
public import Routing.FiniteReference
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section

def branchMean (f : Family) (v : ℤ → ℝ) :=
  match f with | .fromRival => (v 1+v (-1))/2 | _ => v 1

theorem signal_mean {n p} (i : Fin n) (f : Family) (v : ℤ → ℝ) :
    avg (fun X : Patterns n p => v (signInt (reference f (X,X) i)*signInt (X i 0)))=branchMean f v := by
  have square (b : Bool) : signInt b*signInt b=1 := by cases b <;> norm_num [signInt]
  cases f with
  | ground | allStable => simp [reference,target,square,avg_const,branchMean]
  | fromRival =>
    let k := (v 1-v (-1))/2
    let h := (v 1+v (-1))/2
    have ev (x : Fin (p+2) → Bool) : v (signInt (x 1)*signInt (x 0)) = h+k*(sign (x 1)*sign (x 0)) := by
      cases a : x 1 <;> cases b : x 0 <;> norm_num [h,k,sign,signInt,a,b] <;> ring
    have ne : (1:Fin (p+2))≠0 := by intro eq; have := congrArg Fin.val eq; simp at this
    have z := avg_two_coordinates ne sign sign
    change avg (fun X : Patterns n p => v (signInt (X i 1)*signInt (X i 0)))=h
    rw [avg_coordinate i (fun x : Fin (p+2) → Bool => v (signInt (x 1)*signInt (x 0)))]
    simp_rw [ev,avg_add,avg_mul,avg_const,z,sign_mean,mul_zero,add_zero]

theorem binCDF_zero (t : ℤ) : binCDF 0 t = if 0≤t then 1 else 0 := by simp [binCDF,binAvg]

theorem bin_marginal {n p} (X : Patterns n p) (S : Mask n) (i : Fin n) (z : Spins n)
    {a b d : ℕ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (hS : (S i).card=d) :
    avg (fun Y : Patterns n p => if i∈predicted z (X,Y) S ((a:ℝ)/b) then (1:ℝ) else 0) =
      binCDF ((p+1)*d) (cutoff a b d ((p+1)*d) (signInt (z i)*signInt (X i 0))) := by
  have h := finite_joint_reference X S S i z ha hb hd hS hS
  simp only [and_self,inter_self,hS,Nat.sub_self,binCDF_zero,sub_nonneg,ite_pow,one_pow,zero_pow (by decide : 2≠0)] at h
  exact h

def singleReference (a b d m : ℕ) (σ : ℤ) := binCDF m (cutoff a b d m σ)
def jointReference (a b d m ℓ : ℕ) (σ : ℤ) :=
  binAvg ℓ (fun r => binCDF (m-ℓ) (cutoff a b d m σ-r)^2)

theorem finite_ensemble {n p} (S T : Mask n) (i : Fin n) (f : Family)
    {a b d : ℕ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (hS : (S i).card=d) (hT : (T i).card=d) :
    let m := (p+1)*d
    let ℓ := (p+1)*(S i∩T i).card
    let error := fun (M : Mask n) (w : Disorder n p) => i∈predicted (reference f w) w M ((a:ℝ)/b)
    prob (error S) = branchMean f (singleReference a b d m) ∧
    prob (fun w => error S w ∧ error T w) = branchMean f (jointReference a b d m ℓ) := by
  classical
  have event (P : Disorder n p → Prop) : prob P = avg (fun X => avg (fun Y => if P (X,Y) then (1:ℝ) else 0)) := by
    have h : prob P=avg (fun w => if P w then (1:ℝ) else 0) := by simp only [prob,avg,sum_boole]
    exact (h.trans (avg_product _)).trans (avg_exchange _)
  have ref (X Y : Patterns n p) : reference f (X,Y)=reference f (X,X) := by cases f <;> rfl
  dsimp only
  constructor
  · rw [event]
    simp_rw [ref,bin_marginal _ S i _ ha hb hd hS]
    exact signal_mean (p := p) i f (singleReference a b d ((p+1)*d))
  · rw [event]
    simp_rw [ref,finite_joint_reference _ S T i _ ha hb hd hS hT]
    exact signal_mean (p := p) i f (jointReference a b d ((p+1)*d) ((p+1)*(S i∩T i).card))
end
end Cue.Routing
