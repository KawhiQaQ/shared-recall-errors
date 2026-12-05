module
public import Routing.StoredVariance
public import Routing.FiniteCertificates
@[expose] public section
namespace Cue.Routing
open Finset Filter Real
open scoped Topology
noncomputable section

def recurrentMap {n p} (w : Disorder n p) := (n:ℝ)⁻¹ • (bankMap w.1 Finset.univ).comp (bankMap w.1 Finset.univ).adjoint

theorem recurrent_map_apply {n p} (w : Disorder n p) (x : Fin n → ℝ) :
    recurrentMap w (vec x)=vec (Cue.applyK (feedback w) x) := (feedback_operator w x).symm

theorem recurrent_norm {n p} (w : Disorder n p) : ‖recurrentMap w‖ = (n:ℝ)⁻¹*‖bankMap w.1 Finset.univ‖^2 := by
  let A := bankMap w.1 Finset.univ
  have h := ContinuousLinearMap.norm_adjoint_comp_self A.adjoint
  simp only [ContinuousLinearMap.adjoint_adjoint,LinearIsometryEquiv.norm_map] at h
  simp only [recurrentMap,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ)⁻¹ by positivity)]
  change _ * ‖A.comp A.adjoint‖=_
  rw [h,sq]

theorem recurrent_norm_limit (D : Designs) {α : ℝ} (ha : 0<α) :
    Concentrates (p := D.other α) (fun _ w => ‖recurrentMap w‖) 1 := by
  apply concentrate_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [typical_global D ha (half_pos he),(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn
  let w := s.2
  let A := bankMap w.1 Finset.univ
  let e : Space (D.other α s.1+2) := EuclideanSpace.single 0 1
  have col : A e=vec (values (stored w 0)) := by ext j; simp [A,e,bank_column,vec,values,stored]
  have l := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm e) 2
  rw [col,stored_norm_sq,show ‖e‖=1 by simp [e],mul_one] at l
  have hn' : 0<(s.1:ℝ) := Nat.cast_pos.mpr hn
  have upper := (div_le_iff₀ hn').mpr hs
  have lower : 1 ≤ ‖A‖^2/s.1 := (le_div_iff₀ hn').mpr (by simpa only [one_mul] using l)
  change |‖recurrentMap w‖-1|<ε
  rw [recurrent_norm,← div_eq_inv_mul]
  change ‖A‖^2/s.1≤1+ε/2 at upper
  exact abs_lt.mpr ⟨by linarith,by linarith only [upper,he]⟩

theorem sparse_vector_bounds (D : Designs) {α R : ℝ} (ha : 0<α) (hr : 0<R) (h1 : R≤1) :
    ∀ᶠ s in typical (D.other α), ∀ F : Finset (Fin s.1), (F.card:ℝ)≤R*s.1 → ∀ u : Fin s.1 → ℝ,
      (∀ i∉F, u i=0) →
      Cue.pair u (Cue.applyK (feedback s.2) u) ≤ restrictedCoeff R*‖vec u‖^2 ∧
      ‖vec (Cue.applyK (feedback s.2) u)‖^2 ≤ ‖recurrentMap s.2‖*restrictedCoeff R*‖vec u‖^2 := by
  filter_upwards [typical_restricted D ha hr h1,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s spec hn F hF u hu
  have hn' : 0<(s.1:ℝ) := Nat.cast_pos.mpr hn
  have h := (div_le_iff₀ hn').mpr (spec F hF)
  rw [div_eq_inv_mul] at h
  constructor
  · exact (restricted_energy s.2 F u hu).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · have bound := pow_le_pow_left₀ (norm_nonneg _) (restricted_response s.2 F u hu) 2
    simp only [mul_pow] at bound
    apply bound.trans
    rw [recurrent_norm]
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.mpr hn'.le) (sq_nonneg ‖bankMap s.2.1 Finset.univ‖))
    convert mul_le_mul_of_nonneg_right h' (sq_nonneg ‖vec u‖) using 1 <;> ring

theorem stored_ratio {n p d} (S : Mask n) (i : Fin n) {g : ℝ} (hg : 0<g) (degree : (S i).card=d) (hd : 0<d) :
    avg (fun w : Disorder n p => (recurrentAt w i-((n:ℝ)-1)/n)^2) /
      avg (fun w : Disorder n p => (cueAt w S g i-g)^2) = d*((n:ℝ)-1)/(g^2*n^2) := by
  rw [(recurrent_moments i).2,(stored_variances S i g degree hd).2.1]
  have hn : 0<n := Fin.pos i
  push_cast
  field_simp <;> ring

theorem ratio_limit (d : ℕ → ℕ) {limit g : ℝ} (hd : Tendsto (fun n => (d n:ℝ)/n) atTop (𝓝 limit)) :
    Tendsto (fun n : ℕ => (d n:ℝ)*((n:ℝ)-1)/(g^2*n^2)) atTop (𝓝 (limit/g^2)) := by
  have h := hd.mul ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_sub 1)
  simp only [sub_zero,mul_one] at h
  apply (h.div_const (g^2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (d n:ℝ)/n*(1-(n:ℝ)⁻¹)/g^2=_
  by_cases hg : g=0
  · simp [hg]
  · field_simp <;> ring

theorem conditional_power_is_variance {n p d} (S : Mask n) (degree : ∀ i, (S i).card=d) (hd : 0<d)
    (Y : Patterns n p) :
    conditionalPower S Y = avg (fun i => avg (fun x : Fin (p+2) → Bool =>
      (cueNoise ((fun _ => x),Y) S i)^2)) := by
  unfold conditionalPower
  congr 1
  funext i
  have eq (x : Fin (p+2) → Bool) := noise_physical ((fun _ => x),Y) S i (card_pos.mp ((degree i) ▸ hd))
  simp_rw [eq,sign_partial_variance]
  apply sum_congr rfl
  intro m _
  congr 1
  unfold linearSign menuSum masked
  simp [ite_mul,← sum_filter,filter_mem_eq_inter,← mul_sum,div_eq_inv_mul]

theorem balanced_banks {n p d B : ℕ} (S : Mask n) (hn : 0<n) (hd : 0<d) (hB : 0<B)
    (degree : ∀ i, (S i).card=d) (group : Fin n → Fin B)
    (sizes : ∀ i, ((univ.filter fun j => group j=group i).card:ℝ)=(n:ℝ)/B)
    (menus : ∀ i j, (S i∩S j).card=(if group j=group i then d else 0)) :
    let a := ((p+1:ℕ):ℝ)/d
    avg (fun Y : Patterns n p => (conditionalPower S Y-a)^2)/a^2 =
      2*(1-1/(d:ℝ))/((p+1:ℕ)*B) := by
  have h := (shared_variance (p := p) S hn hd degree).2
  have row (i : Fin n) : (∑ j, (((S i∩S j).card:ℝ)*((S i∩S j).card-1)))=((n:ℝ)/B)*(d*(d-1:ℝ)) := by
    have ev (j) : (((S i∩S j).card:ℝ)*((S i∩S j).card-1)) = if group j=group i then d*(d-1:ℝ) else 0 := by rw [menus]; split_ifs <;> simp
    rw [sum_congr rfl (fun j _ => ev j),← sum_filter,sum_const,nsmul_eq_mul,sizes]
  simp_rw [row] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply h.trans
  push_cast
  field_simp <;> ring
end
end Cue.Routing
