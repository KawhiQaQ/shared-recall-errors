module
public import Routing.FiniteMean
public import Routing.RowPair
@[expose] public section
open Finset
namespace Cue.Routing
noncomputable section
variable {n p : ℕ}

/-- The first input column and the gauged non-target columns form an ordinary
uniform product bank, exactly, before any limit. -/
def columnGauge : Patterns n p ≃ (Fin (p+2) → Fin n → Bool) where
  toFun Y m j := if m=0 ∨ Y j 0 = true then Y j m else !(Y j m)
  invFun V j m := if m=0 ∨ V 0 j = true then V m j else !(V m j)
  left_inv := by intro Y; funext j m; by_cases h : m=0 <;> cases ht : Y j 0 <;> simp [h,ht]
  right_inv := by intro V; funext m j; by_cases h : m=0 <;> cases ht : V 0 j <;> simp [h,ht]

theorem columnGauge_bit (Y : Patterns n p) {m : Fin (p+2)} (hm : m ≠ 0) (j : Fin n) :
    sign (columnGauge Y m j) = bit Y (m,j) := by
  cases ht : Y j 0 <;> cases h : Y j m <;> norm_num [columnGauge,bit,sign,ht,h,hm]

theorem sign_mean : avg (fun b : Bool => sign b) = 0 := by simp [avg,sign]

theorem sign_partial_variance {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (S : Finset ι) :
    avg (fun w : ι → Bool => (∑ i ∈ S, c i*sign (w i))^2) = ∑ i ∈ S, (c i)^2 := by
  have h := coordinate_variance S (fun i b => c i*sign b)
    (by intro i _; rw [avg_mul,sign_mean,mul_zero])
  convert h using 1
  apply sum_congr rfl
  intro i _
  simp [avg,sign]

private def switchBit {ι : Type*} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun w := Function.update w i (!(w i))
  invFun w := Function.update w i (!(w i))
  left_inv := by intro w; funext j; by_cases h : j=i <;> simp [h]
  right_inv := by intro w; funext j; by_cases h : j=i <;> simp [h]

/-- Fourth moment used for both conditional covariance concentration and the
Lindeberg estimate; it is uniform over the number and layout of the input lines. -/
theorem sign_partial_fourth {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (S : Finset ι) :
    avg (fun w : ι → Bool => (∑ i ∈ S, c i*sign (w i))^4) ≤ 3*(∑ i ∈ S, (c i)^2)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i S hi ih =>
    let U := fun w : ι → Bool => ∑ j ∈ S, c j*sign (w j)
    let f := fun w : ι → Bool => (c i*sign (w i)+U w)^4
    let e := switchBit i
    have unchanged (w : ι → Bool) : U (e w) = U w := by
      apply sum_congr rfl
      intro j hj
      have hn : j ≠ i := fun h => hi (h ▸ hj)
      simp [e,switchBit,hn]
    have paired (w : ι → Bool) : f w + f (e w) = 2*((U w)^4+(6*(c i)^2)*(U w)^2+(c i)^4) := by
      dsimp only [f]
      rw [unchanged]
      change _ + (c i*sign (Function.update w i (!(w i)) i)+_)^4 = _
      rw [Function.update_self]
      cases h : w i <;> simp [sign] <;> ring
    have pairavg := congrArg avg (funext paired)
    rw [avg_add f (fun w => f (e w)),show avg (fun w => f (e w)) = avg f from avg_equiv e f,
      avg_mul,avg_add,avg_add,avg_mul,avg_const] at pairavg
    have h2 := sign_partial_variance c S
    change avg (fun w => (U w)^2) = _ at h2
    rw [h2] at pairavg
    simp only [sum_insert hi]
    change avg f ≤ _
    change avg (fun w => (U w)^4) ≤ _ at ih
    nlinarith [sq_nonneg ((c i)^2)]

theorem centered_square_mean {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    avg (fun w => (f w-avg f)^2) = avg (fun w => (f w)^2)-(avg f)^2 := by
  have h (w : Ω) : (f w-avg f)^2 = (f w)^2-(2*avg f)*f w+(avg f)^2 := by ring
  simp_rw [h]
  rw [avg_add,avg_sub,avg_mul,avg_const]
  ring

theorem projection_column_moments (c : Fin n → ℝ) :
    avg (fun w : Fin n → Bool => (linearSign c w)^2) = ∑ j, (c j)^2 ∧
    avg (fun w : Fin n → Bool => (linearSign c w)^4) ≤ 3*(∑ j, (c j)^2)^2 :=
  ⟨sign_partial_variance c univ,sign_partial_fourth c univ⟩
end
end Cue.Routing
