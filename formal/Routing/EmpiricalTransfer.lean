module
public import Routing.Empirical
@[expose] public section
open Finset Filter Real
open scoped Topology
namespace Cue.Routing
noncomputable section

theorem avg_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    avg f = avg (fun b => avg (fun a => f (a,b))) := by
  unfold avg
  rw [Fintype.sum_prod_type,sum_comm,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

/-- The first term is the finite array sampling error. The second term is the
mean input-bank error; its proof allows identical menus in every output row. -/
theorem empirical_transfer {ι Ω Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    [Fintype Y] [Nonempty Y] (S : Finset ι) (hs : S.Nonempty) (f : ι → Y → Ω → ℂ) (C : ℂ)
    (bounded : ∀ i ∈ S, ∀ y w, ‖f i y w‖ ≤ 1) :
    avg (fun w : (ι → Ω) × Y => ‖(∑ i ∈ S, f i w.2 (w.1 i))/(S.card:ℂ)-C‖) ≤
    2/√(S.card:ℝ) + (∑ i ∈ S, avg (fun y => ‖complexAvg (f i y)-C‖))/(S.card:ℝ) := by
  let m := fun i y => complexAvg (f i y)
  let c := S.card
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hr : 0 < (c:ℝ) := by exact_mod_cast hs.card_pos
  have one (y : Y) :
      avg (fun w : ι → Ω => ‖(∑ i ∈ S, f i y (w i))/(c:ℂ)-C‖) ≤
        2/√(c:ℝ)+(∑ i ∈ S, ‖m i y-C‖)/(c:ℝ) := by
    have decomp (w : ι → Ω) : (∑ i ∈ S, f i y (w i))/(c:ℂ)-C =
        (∑ i ∈ S, (f i y (w i)-m i y))/(c:ℂ)+(∑ i ∈ S,(m i y-C))/(c:ℂ) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
      dsimp only [c] at *
      field_simp
      ring
    have cent := empirical_complex S hs (fun i => f i y) (fun i hi => bounded i hi y)
    have second : ‖(∑ i ∈ S,(m i y-C))/(c:ℂ)‖ ≤ (∑ i ∈ S, ‖m i y-C‖)/(c:ℝ) := by
      rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) hr.le
    simp_rw [decomp]
    have h := avg_mono (fun w : ι → Ω => norm_add_le ((∑ i ∈ S,(f i y (w i)-m i y))/(c:ℂ)) ((∑ i ∈ S,(m i y-C))/(c:ℂ)))
    rw [avg_add,avg_const] at h
    exact h.trans (add_le_add cent second)
  rw [avg_product]
  apply (avg_mono one).trans_eq
  rw [avg_add,avg_const]
  congr 1
  simp_rw [div_eq_inv_mul]
  rw [avg_mul,avg_sum]

theorem average_limit_by_selection (S : (n : ℕ) → Finset (Fin n))
    (val : (n : ℕ) → Fin n → ℝ) (hpos : ∀ n i, 0 ≤ val n i)
    (nonempty : ∀ᶠ n in atTop, (S n).Nonempty)
    (small : ∀ (k : ℕ → ℕ) (i : (j : ℕ) → Fin (k j)), Tendsto k atTop atTop →
      (∀ j, i j ∈ S (k j)) → Tendsto (fun j => val (k j) (i j)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ S n, val n i)/(S n).card) atTop (𝓝 0) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp nonempty
  let k := fun j => j+N
  have hK : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have ex (j : ℕ) : ∃ i ∈ S (k j), ∀ a ∈ S (k j), val (k j) a ≤ val (k j) i :=
    exists_max_image _ _ (hN _ (by dsimp [k]; omega))
  choose I hI hmax using ex
  have lim := small k I hK hI
  have hup (j : ℕ) : (∑ i ∈ S (k j), val (k j) i)/(S (k j)).card ≤ val (k j) (I j) := by
    have h := sum_le_sum (hmax j)
    rw [sum_const,nsmul_eq_mul] at h
    apply (div_le_iff₀ (show 0 < ((S (k j)).card:ℝ) by exact_mod_cast (hN _ (by dsimp [k]; omega)).card_pos)).mpr
    linarith
  exact (tendsto_add_atTop_iff_nat N).mp (squeeze_zero (fun j => div_nonneg
    (sum_nonneg (fun i _ => hpos _ i)) (Nat.cast_nonneg _)) hup lim)
end
end Cue.Routing
