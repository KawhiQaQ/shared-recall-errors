module
public import Routing.Model
@[expose] public section
open Finset Real
namespace Cue.Routing
noncomputable section

/-- A signed, fixed-budget integer grid. The optional position absorbs unused
budget, allowing an exact stars-and-bars count in every dimension. -/
abbrev Grid (P K : ℕ) := (Fin P → Bool) × Sym (Option (Fin P)) (K*P)

def gridVector {P K : ℕ} (g : Grid P K) (i : Fin P) : ℝ :=
  sign (g.1 i) * ((Sym.equivNatSumOfFintype _ _ g.2).val (some i):ℝ) / (K*√P)

theorem grid_card (P K : ℕ) : Fintype.card (Grid P K) ≤ 2^((K+2)*P) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Sym.card_sym_eq_choose]
  simp only [Fintype.card_option,Fintype.card_fin]
  have h := Nat.choose_le_two_pow (P+1+K*P-1) (K*P)
  calc
    _ ≤ 2^P*2^(P+1+K*P-1) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← pow_add]; congr 1; rw [Nat.add_mul]; omega

/-- Every unit vector has a grid approximation in the unit ball with squared
Euclidean error at most 1/K². Both facts are needed for the covariance net. -/
theorem grid_covers {P K : ℕ} (hp : 0 < P) (hk : 0 < K) (v : Fin P → ℝ)
    (hv : ∑ i, (v i)^2 = 1) : ∃ g : Grid P K,
    (∑ i, (gridVector g i)^2 ≤ 1) ∧ ∑ i, (v i-gridVector g i)^2 ≤ 1/(K:ℝ)^2 := by
  let H : ℝ := K*√P
  have hH : 0 < H := by dsimp [H]; positivity
  let a : Fin P → ℕ := fun i => ⌊H*|v i|⌋₊
  have low (i) : (a i:ℝ) ≤ H*|v i| := Nat.floor_le (mul_nonneg hH.le (abs_nonneg _))
  have high (i) : H*|v i| < (a i:ℝ)+1 := Nat.lt_floor_add_one _
  have l1 : ∑ i, |v i| ≤ √P := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Fin P => (1:ℝ)) (fun i => |v i|)
    simpa [sq_abs,hv] using h
  have bound : ∑ i, a i ≤ K*P := by
    have h₁ := sum_le_sum (s := univ) (fun (i : Fin P) _ => low i)
    rw [← mul_sum] at h₁
    have h₂ := (mul_le_mul_of_nonneg_left l1 hH.le)
    have hr : H * √P = (K:ℝ)*P := by dsimp [H]; rw [mul_assoc,Real.mul_self_sqrt (by positivity)]
    rw [hr] at h₂
    exact_mod_cast h₁.trans h₂
  let m : Option (Fin P) → ℕ := fun o => o.elim (K*P-∑ i, a i) a
  have hm : ∑ o, m o = K*P := by rw [Fintype.sum_option]; change K*P-(∑ i,a i)+(∑ i,a i)=_; omega
  let sym := (Sym.equivNatSumOfFintype _ _).symm ⟨m,hm⟩
  let g : Grid P K := (fun i => decide (0 ≤ v i),sym)
  have coord (i : Fin P) : gridVector g i = (if 0 ≤ v i then (1:ℝ) else -1)*(a i:ℝ)/H := by
    change sign (decide (0 ≤ v i))*((Sym.equivNatSumOfFintype _ _ ((Sym.equivNatSumOfFintype _ _).symm ⟨m,hm⟩)).val (some i):ℝ)/H = _
    rw [Equiv.apply_symm_apply]
    simp [sign,m]
  have per (i : Fin P) : |gridVector g i| ≤ |v i| ∧ |v i-gridVector g i| ≤ 1/H := by
    have hl := (div_le_iff₀ hH).mpr (by simpa [mul_comm] using low i)
    have hh := (lt_div_iff₀ hH).mpr (by simpa [mul_comm] using high i)
    rw [coord]
    by_cases hs : 0 ≤ v i
    · rw [ite_eq_left hs, one_mul,abs_of_nonneg hs] at *
      rw [abs_of_nonneg (by positivity : 0 ≤ (a i:ℝ)/H),abs_of_nonneg (sub_nonneg.mpr hl)]
      exact ⟨hl, by rw [add_div] at hh; linarith⟩
    · have hn : v i ≤ 0 := (lt_of_not_ge hs).le
      rw [ite_eq_right hs,neg_one_mul,abs_of_nonpos hn] at *
      rw [neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (a i:ℝ)/H)]
      rw [abs_of_nonpos (by linarith : v i - -((a i:ℝ)/H) ≤ 0)]
      exact ⟨hl,by rw [add_div] at hh; linarith⟩
  refine ⟨g,?_,?_⟩
  · rw [← hv]
    exact sum_le_sum (fun i _ => sq_le_sq.mpr (per i).1)
  · calc
      _ ≤ ∑ _i : Fin P, (1/H)^2 := sum_le_sum fun i _ => sq_le_sq.mpr
        (by rw [abs_of_pos (by positivity : 0 < 1/H)]; exact (per i).2)
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,H]
        have hP : (P:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
        field_simp
end
end Cue.Routing
