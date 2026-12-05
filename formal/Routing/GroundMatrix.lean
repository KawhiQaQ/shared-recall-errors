module
public import Routing.FiniteCertificates
@[expose] public section
namespace Cue.Routing
open Finset Matrix
open scoped Matrix
noncomputable section

def signMatrix {n p} (w : Disorder n p) : Matrix (Fin n) (Fin (p+2)) ℝ := fun i m => sign (w.1 i m)

def certificateMatrix {n p} (w : Disorder n p) (free : Finset (Fin n)) (U : Fin n → ℤ) (M : ℝ) :=
  (n*M) • (1 : Matrix (Fin (p+2)) (Fin (p+2)) ℝ) -
  (signMatrix w).transpose * Matrix.diagonal (fun i => if i∈free then (U i:ℝ) else 0) * signMatrix w

theorem certificate_form {n p} (w : Disorder n p) (free : Finset (Fin n)) (U : Fin n → ℤ) (M : ℝ)
    (v : Space (p+2)) :
    (v.ofLp ⬝ᵥ (certificateMatrix w free U M *ᵥ v.ofLp)) =
      n*M*‖v‖^2-∑ i∈free, (U i:ℝ)*((bankMap w.1 univ v) i)^2 := by
  let X := signMatrix w
  let W := Matrix.diagonal (fun i => if i∈free then (U i:ℝ) else 0)
  change _ ⬝ᵥ (((n*M) • (1:Matrix _ _ ℝ)-X.transpose*W*X) *ᵥ _) = _
  rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dotProduct_mulVec,Matrix.vecMul_transpose]
  have inner : v.ofLp ⬝ᵥ v.ofLp=‖v‖^2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct,sq]
  rw [inner,smul_eq_mul]
  congr 1
  simp only [dotProduct,W,Matrix.mulVec_diagonal]
  change (∑ i, (X *ᵥ v.ofLp) i*((if i∈free then (U i:ℝ) else 0)*(X *ᵥ v.ofLp) i))=_
  let term (i : Fin n) := (X *ᵥ v.ofLp) i*((if i∈free then (U i:ℝ) else 0)*(X *ᵥ v.ofLp) i)
  change (∑ i, term i)=_
  rw [← Finset.sum_subset (f := term) (subset_univ free) (fun i _ hi => by simp [term,hi])]
  dsimp only [term]
  apply sum_congr rfl
  intro i hi
  rw [if_pos hi,bank_coordinate,if_pos (mem_univ _)]
  change (∑ j, sign (w.1 i j)*v j)*((U i:ℝ)*∑ j, sign (w.1 i j)*v j)=_
  ring

theorem ground_matrix_certificate {n p} (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n)
    (free : Finset (Fin n)) {M : ℝ} (hM : 0<M) (hn : 0<n)
    (pos : ∀ i∈free, 0<actualMargin w S g z i)
    (test : (certificateMatrix w free (fun i => ⌈M/actualMargin w S g z i⌉) M).PosDef) :
    ∀ t, defects z t ⊆ free → t≠z → H w S g z < H w S g t := by
  apply rounded_ground w S g z free _ hM hn pos
  · intro i hi
    exact (div_le_iff₀ (pos i hi)).mp (Int.le_ceil _)
  · intro v hv
    have hne : v.ofLp≠0 := fun h => hv (by ext i; exact congrFun h i)
    have h := test.dotProduct_mulVec_pos hne
    rw [star_trivial,certificate_form] at h
    linarith
end
end Cue.Routing
