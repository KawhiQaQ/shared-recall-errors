module
public import Routing.Operator
@[expose] public section
namespace Cue.Routing
open Filter Finset Set Real MeasureTheory
open scoped Topology
noncomputable section

theorem operator_bad_subset {n P K : ℕ} (hp : 0 < P) (hk : 1 < K)
    (F : Finset (Fin n)) {a : ℝ} (ha : 0 ≤ a) :
    {X | a < ((1-1/(K:ℝ))*‖bankMap (P := P) X F‖)^2} ⊆
      {X | ∃ g : Grid P K, (∑ i, (gridVector g i)^2) ≤ 1 ∧ a ≤ rowPower F X (gridVector g)} := by
  intro X h
  change a < _ at h
  by_contra hfail
  have hg (g : Grid P K) (hunit : ∑ i, (gridVector g i)^2 ≤ 1) : ‖bankMap X F (WithLp.toLp 2 (gridVector g))‖ ≤ √a := by
    apply Real.le_sqrt_of_sq_le
    rw [bank_norm_sq]
    by_contra! hgt
    exact hfail ⟨g,hunit,hgt.le⟩
  have den : 0 < 1-1/(K:ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hk)
  have hbound := (le_div_iff₀ den).mp (operator_net_bound hp hk _ (Real.sqrt_nonneg _) hg)
  rw [mul_comm] at hbound
  have hh := (sq_le_sq₀ (mul_nonneg den.le (norm_nonneg _)) (sqrt_nonneg a)).mpr hbound
  rw [Real.sq_sqrt ha] at hh
  exact h.not_ge hh

theorem grid_global_tail {P K : ℕ} (n : ℕ) (hp : 0 < P) (hk : 1 < K) {t : ℝ} (ht : 1 < t) :
    (uniformLaw (Fin n → Fin P → Bool)).real
      {X | t*n < ((1-1/(K:ℝ))*‖bankMap X univ‖)^2} ≤
    exp (((K+2)*P:ℕ)*log 2 + n*((log t-(t-1))/2)) := by
  let s := (t-1)/(2*t)
  have ht0 : 0 < t := by linarith
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hs1 : s < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hbase : 1-2*s = 1/t := by dsimp [s]; field_simp; ring
  calc
    _ ≤ _ := measureReal_mono (operator_bad_subset hp hk univ (mul_nonneg ht0.le (Nat.cast_nonneg n)))
    _ ≤ _ := grid_tail univ hs hs1 (t*n)
    _ = _ := by
      rw [hbase,Real.sqrt_div zero_le_one,Real.sqrt_one,one_div_one_div,card_univ,Fintype.card_fin]
      have h2 : (2:ℝ)^((K+2)*P) = exp (((K+2)*P:ℕ)*log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
      have h3 : (√t)^n = exp (n*(log t/2)) := by
        rw [← Real.log_sqrt ht0.le,Real.exp_nat_mul,Real.exp_log (sqrt_pos.mpr ht0)]
      rw [h2,h3,← Real.exp_sub,← Real.exp_add]
      congr 1
      dsimp [s]
      field_simp

theorem dimension_tail {P : ℕ → ℕ} (sparse : Tendsto (fun n => (P n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (K : ℕ) {rate : ℝ} (hr : rate < 0) :
    Tendsto (fun n : ℕ => exp ((K*P n:ℕ)*log 2+n*rate)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((sparse.const_mul (K:ℝ)).mul_const (log 2)).add_const rate
  have hn : Tendsto (fun n : ℕ => (K:ℝ)*((P n:ℝ)/n)*log 2+rate) atTop (𝓝 rate) := by simpa using h
  have hh := Real.tendsto_exp_atBot.comp (hnat.atTop_mul_neg hr hn)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
  dsimp [Function.comp_def]
  apply congrArg Real.exp
  push_cast
  field_simp

/-- For P/n→0 the random sign bank has largest squared singular value at
most n(1+epsilon) with probability tending to one, for every epsilon>0. -/
theorem global_spectral {P : ℕ → ℕ} (hP : ∀ᶠ n in atTop, 0 < P n)
    (sparse : Tendsto (fun n => (P n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    {A : ℝ} (hA : 1 < A) :
    Tendsto (fun n => (uniformLaw (Fin n → Fin (P n) → Bool)).real
      {X | A*n < ‖bankMap X univ‖^2}) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => A*(1-1/(k:ℝ))^2) atTop (𝓝 A) := by
    simpa [one_div] using (((hnat.inv_tendsto_atTop.const_sub 1).pow 2).const_mul A)
  obtain ⟨K,hK,hT⟩ := ((eventually_gt_atTop 1).and (hlim.eventually_const_lt hA)).exists
  let t := A*(1-1/(K:ℝ))^2
  have ht : 1 < t := hT
  let rate := (log t-(t-1))/2
  have hr : rate < 0 := by dsimp [rate]; linarith [log_lt_sub_one_of_pos (by linarith : 0 < t) ht.ne']
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ (dimension_tail sparse (K+2) hr)
  filter_upwards [hP] with n hp
  apply (measureReal_mono _).trans (grid_global_tail n hp hK ht)
  intro X h
  change A*n < _ at h
  change A*(1-1/(K:ℝ))^2*n < _
  have hpos : 0 < 1-1/(K:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hK))
  nlinarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hpos)]
end
end Cue.Routing
