module
public import Routing.MatrixTail
@[expose] public section
open Finset Real
namespace Cue.Routing
noncomputable section
abbrev Space (P : ℕ) := EuclideanSpace ℝ (Fin P)

def bankMap {n P} (X : Fin n → Fin P → Bool) (F : Finset (Fin n)) : Space P →L[ℝ] Space n :=
  let A : Matrix (Fin n) (Fin P) ℝ := fun j i => if j ∈ F then sign (X j i) else 0
  A.toEuclideanLin.toContinuousLinearMap

theorem bank_norm_sq {n P} (X : Fin n → Fin P → Bool) (F : Finset (Fin n)) (v : Fin P → ℝ) :
    ‖bankMap X F (WithLp.toLp 2 v)‖^2 = rowPower F X v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ j, (∑ i, (if j ∈ F then sign (X j i) else 0)*v i)^2) = _
  unfold rowPower linearSign
  simp [Finset.sum_ite_irrel,mul_comm]

theorem operator_net_bound {P n K : ℕ} (hP : 0 < P) (hK : 1 < K)
    (L : Space P →L[ℝ] Space n) {A : ℝ} (hA : 0 ≤ A)
    (grid : ∀ g : Grid P K, (∑ i, (gridVector g i)^2) ≤ 1 → ‖L (WithLp.toLp 2 (gridVector g))‖ ≤ A) :
    ‖L‖ ≤ A/(1-1/(K:ℝ)) := by
  have hk : 0 < K := by omega
  have hkr : 1 < (K:ℝ) := by exact_mod_cast hK
  have hv : ‖L‖ ≤ A+‖L‖*(1/(K:ℝ)) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have huv : ∑ i, (v i)^2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq,hv]; norm_num
    obtain ⟨g,hunit,hclose⟩ := grid_covers hP hk (fun i => v i) huv
    let w : Space P := WithLp.toLp 2 (gridVector g)
    have near : ‖v-w‖ ≤ 1/(K:ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 1/(K:ℝ))).mp
      rw [EuclideanSpace.real_norm_sq_eq,div_pow,one_pow]
      exact hclose
    calc
      ‖L v‖ = ‖L w+L (v-w)‖ := by rw [map_sub,add_sub_cancel]
      _ ≤ ‖L w‖+‖L (v-w)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (grid g hunit) ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left near (norm_nonneg _)))
  apply (le_div_iff₀ (show 0 < 1-1/(K:ℝ) by apply sub_pos.mpr; apply (div_lt_one (by positivity : 0 < (K:ℝ))).mpr; exact hkr)).mpr
  linarith
end
end Cue.Routing
