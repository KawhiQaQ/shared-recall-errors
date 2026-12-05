module
public import Routing.GlobalSpectral
@[expose] public section
namespace Cue.Routing
open Real Filter Set Finset MeasureTheory
open scoped Topology
noncomputable section

/-- An exponential penalty per active row allows summing the tail bound over
all supports at once, with no independence assumption on the chosen support. -/
theorem all_supports_tail {n P K : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s < 1/2) (a L : ℝ) :
    (uniformLaw (Fin n → Fin P → Bool)).real
      {X | ∃ F : Finset (Fin n), ∃ g : Grid P K, (∑ i, (gridVector g i)^2) ≤ 1 ∧
        a+L*F.card ≤ rowPower F X (gridVector g)} ≤
      (2:ℝ)^((K+2)*P) / exp (s*a) * (1+(1/√(1-2*s))*exp (-s*L))^n := by
  classical
  let E := fun (F : Finset (Fin n)) => {X : Fin n → Fin P → Bool | ∃ g : Grid P K,
    (∑ i, (gridVector g i)^2) ≤ 1 ∧ a+L*F.card ≤ rowPower F X (gridVector g)}
  change (uniformLaw _).real {X | ∃ F, X ∈ E F} ≤ _
  rw [show {X | ∃ F, X ∈ E F} = ⋃ F ∈ (univ : Finset (Finset (Fin n))), E F by ext; simp]
  apply (measureReal_biUnion_finset_le univ E).trans
  let B := (1/√(1-2*s))*exp (-s*L)
  let C := (2:ℝ)^((K+2)*P)/exp (s*a)
  have point (F : Finset (Fin n)) : (uniformLaw _).real (E F) ≤ C*B^F.card := by
    apply (grid_tail F hs hs1 (a+L*F.card)).trans_eq
    dsimp [C,B]
    rw [mul_pow,← Real.exp_nat_mul,mul_add,Real.exp_add]
    rw [show (F.card:ℝ)*(-s*L) = -(s*(L*F.card)) by ring,Real.exp_neg]
    ring
  calc
    _ ≤ ∑ F : Finset (Fin n), C*B^F.card := sum_le_sum fun F _ => point F
    _ = _ := by
      rw [← mul_sum]
      congr 1
      simpa [B] using (prod_one_add (f := fun _ : Fin n => B) univ).symm

def restrictedCoeff (R : ℝ) := (48-16*log R)*R

theorem restricted_spectral {P : ℕ → ℕ} (hp : ∀ᶠ n in atTop, 0 < P n)
    (sparse : Tendsto (fun n => (P n:ℝ)/(n:ℝ)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1) :
    Tendsto (fun n => (uniformLaw (Fin n → Fin (P n) → Bool)).real
      {X | ∃ F : Finset (Fin n), (F.card:ℝ) ≤ R*n ∧ restrictedCoeff R*n < ‖bankMap X F‖^2})
      atTop (𝓝 0) := by
  let L := -4*log R
  have hL : 0 ≤ L := by dsimp [L]; nlinarith [log_nonpos hR.le h1]
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (dimension_tail sparse 4 (neg_lt_zero.mpr hR))
  filter_upwards [hp] with n hP
  let a := 12*R*n
  have ub := all_supports_tail (n := n) (P := P n) (K := 2) (s := 1/4) (by norm_num) (by norm_num) a L
  apply le_trans (measureReal_mono _) (ub.trans _)
  · rintro X ⟨F,hF,hbad⟩
    refine ⟨F,operator_bad_subset hP (by decide : 1 < 2) F (a := a+L*F.card) (by dsimp [a]; positivity) ?_⟩
    change a+L*F.card < ((1-1/(2:ℝ))*‖bankMap X F‖)^2
    have h := mul_le_mul_of_nonneg_left hF hL
    dsimp [L] at h
    dsimp [a,L,restrictedCoeff] at *
    nlinarith
  · have delta : 1+(1/√(1-2*(1/4:ℝ)))*exp (-(1/4)*L) ≤ exp (2*R) := by
      rw [show -(1/4:ℝ)*L = log R by dsimp [L]; ring,exp_log hR]
      have hc : 1/√(1-2*(1/4:ℝ)) ≤ 2 := by
        norm_num
      linarith [mul_le_mul_of_nonneg_right hc hR.le, Real.add_one_le_exp (2*R)]
    have h := pow_le_pow_left₀ (by positivity) delta n
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    have h2 : (2:ℝ)^((2+2)*(P n)) = exp (((4*(P n):ℕ):ℝ)*log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    rw [h2,← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a]
    ring_nf
    exact le_rfl
end
end Cue.Routing
