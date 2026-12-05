module
public import Routing.EmpiricalTest
@[expose] public section
namespace Cue.Routing
open Filter Real MeasureTheory ProbabilityTheory Finset
open scoped Topology BoundedContinuousFunction
noncomputable section

def LinearGrowth (v : FieldPair → ℝ) (C : ℝ) := ∀ z, |v z| ≤ C*(1+|z.ofLp.1|+|z.ofLp.2|)

theorem branch_integrable (f : Family) (α δ : ℝ) {v : FieldPair → ℝ} (hv : Continuous v)
    {C : ℝ} (growth : LinearGrowth v C) : Integrable v (branchLaw f α δ) := by
  have hi : Integrable (fun x : ℝ => x) normal := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have p (m A B : ℝ) : Integrable v (pairLaw m A B) := by
    change Integrable v ((normal.prod normal).map (fieldPair m A B))
    apply (integrable_map_measure hv.aestronglyMeasurable (by unfold fieldPair; fun_prop)).mpr
    have hs : Integrable (fun x : ℝ×ℝ => m-A*x.2) (normal.prod normal) :=
      (integrable_const _).sub ((hi.comp_snd normal).const_mul _)
    have hb : Integrable (fun x : ℝ×ℝ => B*x.1) (normal.prod normal) := (hi.comp_fst normal).const_mul _
    apply (((integrable_const (1:ℝ)).add (hs.sub hb).abs |>.add (hs.add hb).abs).const_mul C).mono' (by unfold fieldPair; fun_prop)
    exact .of_forall fun x => growth (fieldPair m A B x)
  cases f with
  | ground | allStable => exact p _ _ _
  | fromRival => exact ((p _ _ _).add_measure (p _ _ _)).smul_measure (by norm_num : (2:ENNReal)⁻¹≠⊤)

def clipped (v : FieldPair → ℝ) (hv : Continuous v) (k : ℕ) : FieldPair →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => max (-(k:ℝ)) (min k (v x)),by fun_prop⟩ (2*k) (by
    intro x y
    change |max (-(k:ℝ)) (min k (v x)) - max (-(k:ℝ)) (min k (v y))|≤2*k
    have hi (z : ℝ) : max (-(k:ℝ)) (min k z) ≤ k := max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith [le_max_left (-(k:ℝ)) (min k (v x)),hi (v y)],by linarith [le_max_left (-(k:ℝ)) (min k (v y)),hi (v x)]⟩)

theorem clipped_gap (x : ℝ) {a : ℝ} (ha : 0<a) : |x-max (-a) (min a x)|≤x^2/a := by
  apply (le_div_iff₀ ha).mpr
  rcases le_total x (-a) with h|h
  · rw [min_eq_right (by linarith),max_eq_left h,abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg (show 0≤ -x-a by linarith) (show 0≤ -x by linarith),sq_nonneg a]
  rcases le_total x a with h'|h'
  · rw [min_eq_right h',max_eq_right h]; simp [sq_nonneg]
  · rw [min_eq_left h',max_eq_right (by linarith),abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0≤x by linarith),sq_nonneg a]

theorem clip_integrals (μ : ProbabilityMeasure FieldPair) {v : FieldPair → ℝ} (hv : Continuous v) (hi : Integrable v μ) :
    Tendsto (fun k => ∫ z, clipped v hv k z ∂μ) atTop (𝓝 (∫ z, v z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => |v z|) (fun k => (clipped v hv k).continuous.aestronglyMeasurable) hi.abs
  · intro k
    apply Filter.Eventually.of_forall
    intro z
    change |max (-(k:ℝ)) (min k (v z))| ≤ |v z|
    have hk := Nat.cast_nonneg (α := ℝ) k
    rcases le_total (v z) (-k) with h|h
    · rw [min_eq_right (by linarith),max_eq_left h,abs_neg,abs_of_nonneg hk,abs_of_nonpos (by linarith)]; linarith
    rcases le_total (v z) k with h'|h'
    · rw [min_eq_right h',max_eq_right h]
    · rw [min_eq_left h',max_eq_right (by linarith),abs_of_nonneg hk,abs_of_nonneg (by linarith)]; exact h'
  · apply Filter.Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |v z|)] with k hk
    change v z=max (-(k:ℝ)) (min k (v z))
    obtain ⟨l,u⟩ := abs_le.mp hk
    rw [min_eq_right u,max_eq_right l]

theorem growth_square_typical (D : Designs) (f : Family) {α C : ℝ} (ha : 0<α) (v : FieldPair → ℝ)
    (hC : 0≤C) (growth : LinearGrowth v C) :
    ∀ᶠ s in typical (D.other α), fieldTest f s.2 (D.first α s.1) (D.second α s.1) (fun z => (v z)^2) ≤
      3*C^2*(9+4*α) := by
  have b : α<α+1 := by linarith
  filter_upwards [(concentrate_iff.mp (power_concentrates D ha)).eventually_lt_const b,
    (concentrate_iff.mp (power_concentrates D.swap ha)).eventually_lt_const b,
    (typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hS hT hn
  let w := s.2
  let S := D.first α s.1
  let T := D.second α s.1
  letI : NeZero s.1 := ⟨hn.ne'⟩
  have one (i) (M : Mask s.1) : (sign (reference f w i)*field w M i)^2≤2+2*(cueNoise w M i)^2 := by
    rw [mul_pow,show sign (reference f w i)^2=1 by rw [sq,sign_sq],one_mul]
    unfold cueNoise
    have z := sign_sq (target w i)
    nlinarith only [sq_nonneg (field w M i-2*sign (target w i)),z]
  have each (i : Fin s.1) :
      let z := WithLp.toLp 2 (sitePair f w S T i)
      (v z)^2 ≤ 3*C^2*(5+2*(cueNoise w S i)^2+2*(cueNoise w T i)^2) := by
    intro z
    let x := z.ofLp.1
    let y := z.ofLp.2
    have hs := pow_le_pow_left₀ (abs_nonneg _) (growth z) 2
    rw [sq_abs,mul_pow] at hs
    have bound : (1+|x|+|y|)^2≤3*(1+x^2+y^2) := by
      nlinarith only [sq_nonneg (1-|x|),sq_nonneg (1-|y|),sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
    have coords : 1+x^2+y^2≤5+2*(cueNoise w S i)^2+2*(cueNoise w T i)^2 := by
      change 1+(sign _*field w S i)^2+(sign _*field w T i)^2 ≤ _
      linarith only [one i S,one i T]
    exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg C),mul_le_mul_of_nonneg_left coords (sq_nonneg C)])
  have m := avg_mono each
  simp only [avg_mul,avg_add,avg_const] at m
  change noisePower w S<_ at hS
  change noisePower w T<_ at hT
  apply m.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 5+2*noisePower w S+2*noisePower w T≤_
  linarith

theorem linear_test (D : Designs) (C : CommonChange D) (f : Family) {α : ℝ} (ha : 0<α)
    (v : FieldPair → ℝ) (hv : Continuous v) {K : ℝ} (hK : 0≤K) (growth : LinearGrowth v K) :
    Concentrates (p := D.other α) (fun n w => fieldTest f w (D.first α n) (D.second α n) v)
      (∫ z, v z ∂(branchLaw f α (C.delta α))) := by
  let μ := branchLaw f α (C.delta α)
  let B := 3*K^2*(9+4*α)
  apply concentrate_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small := Metric.tendsto_nhds.mp (clip_integrals μ hv (branch_integrable f _ _ hv growth)) (ε/3) (by positivity)
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (B/(ε/3)))
  obtain ⟨k,hint,hbig,hk⟩ := (small.and (large.and (eventually_gt_atTop (0:ℕ)))).exists
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hB : B/k < ε/3 := (div_lt_iff₀ hk').mpr (by have h := (div_lt_iff₀ (show 0<ε/3 by positivity)).mp hbig; linarith)
  let u := clipped v hv k
  have hmid := Metric.tendsto_nhds.mp (concentrate_iff.mp (bounded_test D C f ha u)) (ε/3) (by positivity)
  filter_upwards [hmid,growth_square_typical D f ha v hK growth] with s hm hs
  let Z := fun i => WithLp.toLp 2 (sitePair f s.2 (D.first α s.1) (D.second α s.1) i)
  have hgap : |avg (fun i => v (Z i))-avg (fun i => u (Z i))|≤B/k := by
    rw [← avg_sub]
    apply le_trans (b := avg (fun i => |v (Z i)-u (Z i)|)) _ _
    · unfold avg
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Fin s.1)) : (0:ℝ) ≤ (Fintype.card (Fin s.1):ℝ))]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    · have bound := avg_mono (fun i => clipped_gap (v (Z i)) hk')
      change _≤_ at bound
      apply bound.trans
      change avg (fun i => (v (Z i))^2/(k:ℝ)) ≤ _
      unfold avg
      rw [← sum_div]
      apply (le_div_iff₀ hk').mpr
      convert hs using 1
      unfold fieldTest avg
      dsimp [Z]
      rw [div_right_comm,div_mul_cancel₀ _ hk'.ne']
  change |avg (fun i => v (Z i))-(∫ z, v z ∂μ)|<ε
  change |avg (fun i => u (Z i))-(∫ z, u z ∂μ)|<ε/3 at hm
  change |(∫ z, u z ∂μ)-(∫ z, v z ∂μ)|<ε/3 at hint
  linarith only [abs_sub_le (avg (fun i => v (Z i))) (avg (fun i => u (Z i))) (∫ z, v z ∂μ),
    abs_sub_le (avg (fun i => u (Z i))) (∫ z, u z ∂μ) (∫ z, v z ∂μ),hgap,hB,hm,hint]
end
end Cue.Routing
