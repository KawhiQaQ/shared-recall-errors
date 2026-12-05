module
public import Routing.NoisePower
@[expose] public section
namespace Cue.Routing
open Finset Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def cueNoise {n p} (w : Disorder n p) (S : Mask n) (i : Fin n) := field w S i-sign (target w i)

def noisePower {n p} (w : Disorder n p) (S : Mask n) := avg (fun i => (cueNoise w S i)^2)

theorem noise_physical {n p} (w : Disorder n p) (S : Mask n) (i : Fin n) (hs : (S i).Nonempty) :
    cueNoise w S i = ∑ m ∈ univ.erase (0 : Fin (p+2)),
      linearSign (masked (S i) ((S i).card:ℝ)⁻¹) (columnGauge w.2 m)*sign (w.1 i m) := by
  have hc : ((S i).card:ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold cueNoise field target
  rw [← sum_erase_add _ _ (mem_univ (0:Fin (p+2))),add_div]
  simp only [sign_sq,sum_const,nsmul_eq_mul,mul_one,mul_div_cancel_right₀ _ hc,add_sub_cancel_right]
  rw [sum_div]
  apply sum_congr rfl
  intro m hm
  unfold linearSign
  simp_rw [columnGauge_bit w.2 (mem_erase.mp hm).1]
  simp [masked,bit,ite_mul,← mul_sum,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem finite_noise_power {n p d : ℕ} (S : Mask n) (hd : ∀ i, (S i).card=d) (hn : 0<n) (hd0 : 0<d) :
    let a := ((p+1:ℕ):ℝ)/d
    let e := 3*((p+1:ℕ):ℝ)/(d:ℝ)^2
    avg (fun w : Disorder n p => (noisePower w S-a)^2) ≤ 2*(3*(e+a^2)/(n:ℝ))+2*e := by
  letI : NeZero n := ⟨hn.ne'⟩
  let A := (univ : Finset (Fin (p+2))).erase 0
  let c := fun i => masked (S i) (d:ℝ)⁻¹
  let U := fun i (Y : Patterns n p) m => linearSign (c i) (columnGauge Y m)
  let V := fun i (Y : Patterns n p) => ∑ m ∈ A, (U i Y m)^2
  let H := fun i (Y : Patterns n p) (x : Fin (p+2) → Bool) => ∑ m ∈ A, U i Y m*sign (x m)
  let a := ((p+1:ℕ):ℝ)/d
  let e := 3*((p+1:ℕ):ℝ)/(d:ℝ)^2
  have hc (i) : ∑ j, (c i j)^2 = (d:ℝ)⁻¹ := by
    dsimp [c,masked]
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,filter_mem_eq_inter,Finset.univ_inter,sum_const,nsmul_eq_mul,hd]
    field_simp
  have moments (i) : avg (V i)=a ∧ avg (fun Y => (V i Y-a)^2) ≤ e := by
    let W := fun (Y : Fin (p+2) → Fin n → Bool) => ∑ m ∈ A, (linearSign (c i) (Y m))^2
    have h := coordinate_power A (linearSign (c i)) (projection_column_moments (c i)).1 (projection_column_moments (c i)).2
    rw [hc] at h
    have ca : A.card=p+1 := by simp [A]
    simp only [ca] at h
    change avg (W ∘ columnGauge)=a ∧ avg ((fun Y => (W Y-a)^2) ∘ columnGauge) ≤ e
    rw [avg_equiv,avg_equiv]
    simpa only [a,e,div_eq_mul_inv,inv_pow,W] using h
  have hv (i Y) : avg (fun x => (H i Y x)^2) = V i Y := sign_partial_variance _ _
  have h := array_second_error (fun i Y x => (H i Y x)^2) a e (3*(e+a^2))
    (by intro i; simp_rw [hv]; exact (moments i).2) (by
      intro i
      have h4 (Y : Patterns n p) : avg (fun x => ((H i Y x)^2)^2) ≤ 3*(V i Y)^2 := by
        simpa only [← pow_mul] using sign_partial_fourth (U i Y) A
      apply (avg_mono h4).trans
      rw [avg_mul]
      have he := (moments i).2
      rw [← (moments i).1,centered_square_mean,(moments i).1] at he
      linarith)
  have eq (w : Disorder n p) : noisePower w S=avg (fun i => (H i w.2 (w.1 i))^2) := by
    unfold noisePower
    congr 1
    funext i
    rw [noise_physical w S i (card_pos.mp (hd0.trans_le (hd i).ge)),hd]
  simp_rw [eq]
  simpa only [Fintype.card_fin] using h

theorem power_concentrates (D : Designs) {α : ℝ} (ha : 0<α) :
    Concentrates (p := D.other α) (fun n w => noisePower w (D.first α n)) α := by
  let a := fun n => ((D.other α n:ℝ)+1)/D.fanIn α n
  let e := fun n => 3*a n/(D.fanIn α n)
  have hA : Tendsto a atTop (𝓝 α) := D.load α ha
  have hdi : Tendsto (fun n => (D.fanIn α n:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (D.fanIn_infty α ha)).inv_tendsto_atTop
  have he : Tendsto e atTop (𝓝 0) := by simpa [e,div_eq_mul_inv] using (hA.const_mul 3).mul hdi
  have hni := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hup : Tendsto (fun n => 2*(3*(e n+(a n)^2)/(n:ℝ))+2*e n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((((he.add (hA.pow 2)).const_mul 3).mul hni).const_mul 2).add (he.const_mul 2)
  let Z := fun n (w : Disorder n (D.other α n)) => noisePower w (D.first α n)
  have hsq : Tendsto (fun n => avg (fun w => (Z n w-a n)^2)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n => avg_nonneg (fun w => sq_nonneg _)) _ hup
    filter_upwards [eventually_gt_atTop (0:ℕ),(D.fanIn_infty α ha).eventually (eventually_gt_atTop (0:ℕ))] with n hn hd
    have hh := finite_noise_power (p := D.other α n) (D.first α n) (fun i => (D.degrees α n i).1) hn hd
    have eq : e n = 3*((D.other α n:ℝ)+1)/(D.fanIn α n:ℝ)^2 := by dsimp [e,a]; ring
    simpa only [Z,eq,a,Nat.cast_add,Nat.cast_one] using hh
  intro ε hε
  have half := half_pos hε
  apply squeeze_zero' (.of_forall fun n => prob_nonneg' _) _ (show Tendsto (fun n => avg (fun w => (Z n w-a n)^2)/(ε/2)^2) atTop (𝓝 0) by simpa using hsq.div_const ((ε/2)^2))
  filter_upwards [Metric.tendsto_nhds.mp hA (ε/2) half] with n hn
  rw [← disorder_probability]
  apply (measureReal_mono _).trans (avg_markov (fun w => sq_nonneg (Z n w-a n)) (sq_pos_of_pos half))
  intro w hw
  change ε < |Z n w-α| at hw
  have hdist : |a n-α| < ε/2 := hn
  have hab := abs_sub_le (Z n w) (a n) α
  change (ε/2)^2 ≤ (Z n w-a n)^2
  apply sq_le_sq.mpr
  rw [abs_of_pos half]
  linarith
end
end Cue.Routing
