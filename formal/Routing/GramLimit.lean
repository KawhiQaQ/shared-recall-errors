module
public import Routing.SpectralLower
@[expose] public section
namespace Cue.Routing
open Finset Filter Real
open scoped Topology
noncomputable section

def centeredGram {P n : ℕ} (A : Space P →L[ℝ] Space n) :=
  (n:ℝ)⁻¹ • (A.adjoint.comp A) - ContinuousLinearMap.id ℝ (Space P)

theorem gram_form {P n} (A : Space P →L[ℝ] Space n) (v : Space P) :
    inner ℝ (centeredGram A v) v = (n:ℝ)⁻¹*‖A v‖^2-‖v‖^2 := by
  simp [centeredGram,inner_sub_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]

theorem gram_symmetric {P n} (A : Space P →L[ℝ] Space n) : (centeredGram A).IsSymmetric := by
  intro x y
  simp [centeredGram,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]

theorem quadratic_net {P} (hP : 0<P) (G : Space P →L[ℝ] Space P) (symmetric : G.IsSymmetric)
    {η : ℝ} (he : 0≤η) (grid : ∀ g : Grid P 4, (∑ i, (gridVector g i)^2)≤1 →
      let w := WithLp.toLp 2 (gridVector g)
      |inner ℝ (G w) w|≤η) : ‖G‖≤2*η := by
  have bound (x : Space P) (hx : ‖x‖=1) : |inner ℝ (G x) x| ≤ η+‖G‖/2 := by
    have unit : ∑ i, (x i)^2=1 := by rw [← EuclideanSpace.real_norm_sq_eq,hx]; norm_num
    obtain ⟨g,hu,hclose⟩ := grid_covers hP (by decide : 0<4) (fun i => x i) unit
    let w : Space P := WithLp.toLp 2 (gridVector g)
    have hw : ‖w‖≤1 := by apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp; simpa only [EuclideanSpace.real_norm_sq_eq,one_pow] using hu
    have hd : ‖x-w‖≤1/4 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mp
      rw [EuclideanSpace.real_norm_sq_eq,div_pow,one_pow]
      exact hclose
    have h₁ := (abs_real_inner_le_norm (G (x-w)) x).trans (mul_le_mul_of_nonneg_right (G.le_opNorm _) (norm_nonneg x))
    have h₂ := (abs_real_inner_le_norm (G w) (x-w)).trans (mul_le_mul_of_nonneg_right (G.le_opNorm _) (norm_nonneg _))
    rw [hx,mul_one] at h₁
    have h₂' : ‖G‖*‖w‖*‖x-w‖ ≤ ‖G‖*(1/4) := by
      apply (mul_le_mul (mul_le_of_le_one_right (norm_nonneg G) hw) hd (norm_nonneg _) (norm_nonneg G))
    have id : inner ℝ (G x) x=inner ℝ (G (x-w)) x+inner ℝ (G w) (x-w)+inner ℝ (G w) w := by
      rw [map_sub,inner_sub_left,inner_sub_right]; ring
    rw [id]
    have g0 := grid g hu
    change |inner ℝ (G w) w|≤η at g0
    linarith only [abs_add_le (inner ℝ (G (x-w)) x+inner ℝ (G w) (x-w)) (inner ℝ (G w) w),
      abs_add_le (inner ℝ (G (x-w)) x) (inner ℝ (G w) (x-w)),h₁,h₂,h₂',mul_le_mul_of_nonneg_left hd (norm_nonneg G),g0]
  have h : ‖G‖ ≤ η+‖G‖/2 := by
    calc ‖G‖ = _ := G.norm_eq_iSup_rayleighQuotient symmetric
         _ ≤ _ := ?_
    apply ciSup_le
    intro x
    by_cases hx : x=0
    · subst x; simp; positivity
    have hu : ‖(‖x‖⁻¹ : ℝ) • x‖=1 := by simp [norm_smul,hx]
    rw [← G.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx) : (‖x‖⁻¹:ℝ)≠0)]
    rw [ContinuousLinearMap.rayleighQuotient,hu,one_pow,div_one]
    exact bound _ hu
  linarith

theorem gram_concentrates (D : Designs) {α : ℝ} (ha : 0<α) :
    Concentrates (p := D.other α) (fun _ w => ‖centeredGram (bankMap w.1 Finset.univ)‖) 0 := by
  apply concentrate_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have he : 0<η := by dsimp [η]; positivity
  filter_upwards [typical_lower_grid D ha he 4,typical_global D ha he,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s low high hn
  let A := bankMap s.2.1 Finset.univ
  have hn' : 0<(s.1:ℝ) := Nat.cast_pos.mpr hn
  have h := quadratic_net (Nat.zero_lt_succ _) (centeredGram A) (gram_symmetric A) he.le (fun g hu => by
    let w : Space (D.other α s.1+2) := WithLp.toLp 2 (gridVector g)
    have norm : ‖w‖^2=∑ i, (gridVector g i)^2 := EuclideanSpace.real_norm_sq_eq _
    have pow : ‖A w‖^2=rowPower Finset.univ s.2.1 (gridVector g) := bank_norm_sq _ _ _
    have lower := low g hu
    rw [← pow,← norm] at lower
    have upper := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm w) 2
    rw [mul_pow] at upper
    change ‖A‖^2≤(1+η)*s.1 at high
    have ub := upper.trans (mul_le_mul_of_nonneg_right high (sq_nonneg ‖w‖))
    have bound := mul_le_mul_of_nonneg_left (norm.le.trans hu) he.le
    change |inner ℝ (centeredGram A w) w|≤η
    rw [gram_form,← div_eq_inv_mul]
    apply abs_le.mpr
    constructor
    · apply (le_sub_iff_add_le).mpr
      apply (le_div_iff₀ hn').mpr
      linarith only [lower]
    · apply (sub_le_iff_le_add).mpr
      apply (div_le_iff₀ hn').mpr
      nlinarith only [ub,mul_le_mul_of_nonneg_right bound hn'.le])
  change |‖centeredGram A‖-0|<ε
  rw [sub_zero,abs_of_nonneg (norm_nonneg _)]
  dsimp only [η] at h; linarith
end
end Cue.Routing
