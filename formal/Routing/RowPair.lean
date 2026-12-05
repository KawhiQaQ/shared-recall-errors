module
public import Routing.Projection
@[expose] public section
open Finset Filter Real
open scoped Topology
namespace Cue.Routing
noncomputable section
variable {n p : ℕ}

def masked {β : Type*} [DecidableEq β] (s : Finset β) (c : ℝ) (a : β) :=
  if a ∈ s then c else 0

private theorem sum_mask {β : Type*} [DecidableEq β] (s t : Finset β) (hst : s ⊆ t)
    (c : ℝ) : ∑ a ∈ t, masked s c a = s.card*c := by
  simp [masked,inter_eq_right.mpr hst]

private theorem support_inter (M N : Finset (Fin n)) :
    (support (p := p) M ∩ support N).card = (p+1)*(M ∩ N).card := by
  simp [support,product_inter_product]

private theorem support_card (M : Finset (Fin n)) :
    (support (p := p) M).card = (p+1)*M.card := by simp [support]

/-- Use one coordinate for each (unclamped memory,input) pair. Shared input
lines in the two menus contribute their sum to a single coefficient. -/
def rowWeight (X : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) (x y : ℝ) (a : Index n p) :=
  coeffAt X i a * (masked (support M) x a + masked (support N) y a)

theorem row_projection (X Y : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) (x y : ℝ) :
    ∑ a ∈ support M ∪ support N, rowWeight X i M N x y a * bit Y a =
      x*rawNoise X i M Y + y*rawNoise X i N Y := by
  let A := support (p := p) M
  let B := support (p := p) N
  have single (S T : Finset (Index n p)) (hs : S ⊆ T) (z : ℝ) :
      ∑ a ∈ T, masked S z a * (coeffAt X i a * bit Y a) =
        z*∑ a ∈ S, coeffAt X i a * bit Y a := by
    simp [masked,ite_mul,inter_eq_right.mpr hs,mul_sum]
  calc
    _ = ∑ a ∈ A ∪ B, (masked A x a*(coeffAt X i a*bit Y a)+masked B y a*(coeffAt X i a*bit Y a)) := by
      apply sum_congr rfl
      intro a _
      dsimp [rowWeight,A,B]
      ring
    _ = _ := by rw [sum_add_distrib,single _ _ subset_union_left,single _ _ subset_union_right]; rfl

theorem row_variance (X : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) (x y : ℝ) :
    ∑ a ∈ support M ∪ support N, (rowWeight X i M N x y a)^2 =
    ((p+1:ℕ):ℝ)*(M.card*x^2+N.card*y^2+2*(M ∩ N).card*x*y) := by
  let A := support (p := p) M
  let B := support (p := p) N
  have hid (a : Index n p) : (rowWeight X i M N x y a)^2 =
      masked A (x^2) a + masked B (y^2) a + masked (A ∩ B) (2*x*y) a := by
    have hsq : (coeffAt X i a)^2 = 1 := by rw [pow_two]; exact sign_sq _
    by_cases ha : a ∈ A <;> by_cases hb : a ∈ B <;>
      simp [rowWeight,masked,← show A = support M from rfl,← show B = support N from rfl,ha,hb,mul_pow,hsq]; ring
  simp_rw [hid]
  rw [sum_add_distrib,sum_add_distrib,sum_mask _ _ subset_union_left,sum_mask _ _ subset_union_right,
    sum_mask _ _ (inter_subset_left.trans subset_union_left)]
  simp only [B,support_inter,support_card,Nat.cast_mul]
  ring

theorem row_weight_bound (X : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) (x y : ℝ) (a : Index n p) :
    |rowWeight X i M N x y a| ≤ |x|+|y| := by
  have hsign : |coeffAt X i a| = 1 := by cases h : X i a.1 <;> norm_num [coeffAt,sign,h]
  unfold rowWeight
  rw [abs_mul,hsign,one_mul]
  apply (abs_add_le _ _).trans
  unfold masked
  split_ifs <;> simp [abs_nonneg]; positivity

/-- Finite joint characteristic function of two clamped fields on the same output.
The two layouts share the random banks and the sign on each common coordinate. -/
theorem row_pair_char (X : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) (x y : ℝ) :
    (∑ Y : Patterns n p, Complex.exp (Complex.I*(x*rawNoise X i M Y+y*rawNoise X i N Y:ℝ))) /
      (Fintype.card (Patterns n p):ℂ) =
    ∏ a ∈ support M ∪ support N, (Real.cos (rowWeight X i M N x y a):ℂ) := by
  have h := bit_characteristic (support M ∪ support N) (rowWeight X i M N x y) (by
    intro a ha
    rcases mem_union.mp ha with h|h <;> exact (mem_erase.mp (mem_product.mp h).1).1)
  simpa only [row_projection] using h

end
end Cue.Routing
