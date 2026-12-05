module
public import Routing.EmpiricalTransfer
public import Routing.Concentration
@[expose] public section
namespace Cue.Routing
open Finset Real Filter
noncomputable section

theorem coordinate_power {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (S : Finset ι) (U : Ω → ℝ) {v : ℝ} (hv : avg (fun b => (U b)^2)=v)
    (h4 : avg (fun b => (U b)^4) ≤ 3*v^2) :
    let W := fun Y : ι → Ω => ∑ m ∈ S, (U (Y m))^2
    avg W=S.card*v ∧ avg (fun Y => (W Y-S.card*v)^2) ≤ 3*S.card*v^2 := by
  let W := fun Y : ι → Ω => ∑ m ∈ S, (U (Y m))^2
  change avg W=_ ∧ _
  constructor
  · unfold W
    rw [avg_sum]
    simp_rw [avg_coordinate (f := fun y => (U y)^2),hv]
    simp
  · have hz : avg (fun y => (U y)^2-v)=0 := by rw [avg_sub,avg_const,hv,sub_self]
    have he (Y : ι → Ω) : (W Y-S.card*v) = ∑ m ∈ S, ((U (Y m))^2-v) := by simp [W,sum_sub_distrib]
    change avg (fun Y => (W Y-S.card*v)^2) ≤ _
    simp_rw [he]
    rw [coordinate_variance S (fun _ y => (U y)^2-v) (fun _ _ => hz)]
    have small : avg (fun y => ((U y)^2-v)^2) ≤ 3*v^2 := by
      rw [← hv,centered_square_mean,hv]
      simp only [← pow_mul] at *
      nlinarith [sq_nonneg v]
    simpa [mul_assoc,mul_left_comm,mul_comm] using
      (sum_le_sum (s := S) fun _ _ => small)

theorem avg_square_le {ι : Type*} [Fintype ι] [Nonempty ι] (h : ι → ℝ) :
    (avg h)^2 ≤ avg (fun i => (h i)^2) := by
  have hn := avg_nonneg (fun i => sq_nonneg (h i-avg h))
  rw [centered_square_mean] at hn
  linarith

theorem avg_exchange {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [← sum_div,← sum_div,sum_comm]
  ring

/-- Integrated conditional variance bound for independent output rows and an
arbitrarily correlated bank of row coefficients. -/
theorem array_second_error {ι Ω Y : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] [Fintype Y] [Nonempty Y]
    (g : ι → Y → Ω → ℝ) (a e K : ℝ)
    (hcenter : ∀ i, avg (fun y => (avg (g i y)-a)^2) ≤ e)
    (hsecond : ∀ i, avg (fun y => avg (fun b => (g i y b)^2)) ≤ K) :
    avg (fun w : (ι → Ω) × Y => (avg (fun i => g i w.2 (w.1 i))-a)^2) ≤
      2*(K/(Fintype.card ι))+2*e := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let v := fun i y => avg (g i y)
  let diff := fun (y : Y) (x : ι → Ω) => avg (fun i => g i y (x i)-v i y)
  have conditional (y : Y) : avg (fun x => (diff y x)^2) ≤ (avg (fun i => avg (fun b => (g i y b)^2)))/n := by
    let h := fun i b => g i y b-v i y
    have he (x : ι → Ω) : (diff y x)^2 = (n^2)⁻¹*(∑ i,h i (x i))^2 := by dsimp [diff,avg,n,h]; ring
    simp_rw [he]
    rw [avg_mul,coordinate_variance univ h (by intro i _; simp [h,v,avg_sub,avg_const])]
    have hh := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
      show avg (fun b => (h i b)^2) ≤ avg (fun b => (g i y b)^2) by
        dsimp [h,v]; rw [centered_square_mean]; linarith [sq_nonneg (avg (g i y))])
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n^2)⁻¹)).trans
    dsimp only [avg,n]
    apply le_of_eq
    ring
  have cs : avg (fun y => avg (fun x => (diff y x)^2)) ≤ K/n := by
    apply (avg_mono conditional).trans
    simp only [div_eq_inv_mul,avg_mul]
    rw [avg_exchange (fun y i => avg (fun b => (g i y b)^2))]
    exact mul_le_mul_of_nonneg_left ((avg_mono hsecond).trans_eq (avg_const K)) (inv_nonneg.mpr hn.le)
  have cm : avg (fun y => (avg (fun i => v i y)-a)^2) ≤ e := by
    have h (y : Y) : (avg (fun i => v i y)-a)^2 ≤ avg (fun i => (v i y-a)^2) := by
      simpa only [avg_sub,avg_const] using avg_square_le (fun i => v i y-a)
    apply (avg_mono h).trans
    rw [avg_exchange (fun y i => (v i y-a)^2)]
    exact (avg_mono hcenter).trans_eq (avg_const e)
  have point (y : Y) (x : ι → Ω) : (avg (fun i => g i y (x i))-a)^2 ≤
      2*(diff y x)^2 + 2*(avg (fun i => v i y)-a)^2 := by
    have he : diff y x = avg (fun i => g i y (x i)) - avg (fun i => v i y) := avg_sub _ _
    rw [he]
    nlinarith [sq_nonneg ((avg (fun i => g i y (x i))-avg (fun i => v i y))-(avg (fun i => v i y)-a))]
  rw [avg_product]
  apply (avg_mono fun y => avg_mono (point y)).trans
  simp_rw [avg_add,avg_mul,avg_const]
  linarith
end
end Cue.Routing
