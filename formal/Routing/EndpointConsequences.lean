module
public import Routing.PhysicalBounds
public import Routing.ReportedShell
public import Routing.PhysicalConsequences
@[expose] public section
namespace Cue.Routing
open Finset Real Filter
open scoped Topology
noncomputable section

theorem fair_strong_gain (D : Designs) {g : ℝ} (hg : 1<g) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ᶠ s in typical (D.other α),
      ∀ (x : ℕ → Spins s.1) (i : ℕ → Fin s.1), (∀ j N, ∃ k ≥ N, i k=j) →
      (∀ k, x (k+1)=visit s.2 (D.first α s.1) g (x k) (i k)) →
      ∃ N, (∀ k ≥ N, x k=x N) ∧ distanceRate (target s.2) (x N)≤ε := by
  have h : allowed .allStable g := hg
  filter_upwards [target_coarse D h (by decide),(radius_zero (exponent_pos h)).eventually_lt_const he] with α coarse hr
  filter_upwards [coarse,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s hs hn x i fair step
  obtain ⟨N,fix,st,_⟩ := fair_termination s.2 (D.first α s.1) g x i fair step
  exact ⟨N,fix,((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (hs (x N) st)).trans hr.le⟩

theorem stable_load_rate (D : Designs) {α g ε : ℝ} (ha : 0<α) (hg : 1<g) (he : 0<ε) :
    ∀ᶠ s in typical (D.other α), ∀ t, Stable s.2 (D.first α s.1) g t →
      distanceRate (target s.2) t ≤ g^2*α/(g-1)^2+ε := by
  let b := g-1
  have hb : 0<b := sub_pos.mpr hg
  let τ := ε*b^2/(6*b+g^2)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have eq : (6*b+g^2)*τ=ε*b^2 := by dsimp [τ]; field_simp
  filter_upwards [(concentrate_iff.mp (power_concentrates D ha)).eventually_lt_const (show α<α+τ by linarith),
    typical_global D ha hτ,typical_residual D .allStable ha hτ,(typical_size _).eventually (eventually_gt_atTop (0:ℕ))] with s pow gl res hn t st
  letI : NeZero s.1 := ⟨hn.ne'⟩
  let S := D.first α s.1
  let r := distanceRate (target s.2) t
  let V := noisePower s.2 S
  have h := stable_gain_bound s.2 S t (by linarith : 0≤g) hτ.le hn st gl res
  have hr : 0≤r := by dsimp [r,distanceRate]; positivity
  have h1 : r≤1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast card_finset_fin_le (defects (target s.2) t))
  have hv : 0≤V := by unfold V noisePower; apply avg_nonneg; intro; positivity
  have bound : 2*b*g*√(r*V) ≤ b^2*r+g^2*V := by
    rw [sqrt_mul hr]
    nlinarith only [sq_nonneg (b*√r-g*√V),show (b*√r)^2=b^2*r by rw [mul_pow,sq_sqrt hr],
      show (g*√V)^2=g^2*V by rw [mul_pow,sq_sqrt hv]]
  change b*r≤2*τ*r+τ+g*√(r*V) at h
  change V<α+τ at pow
  change r≤g^2*α/b^2+ε
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h hb.le,bound,eq,mul_le_mul_of_nonneg_left h1 (mul_nonneg hb.le hτ.le),mul_le_mul_of_nonneg_left pow.le (sq_nonneg g)]

theorem shared_menu {n p d : ℕ} (S : Mask n) (hn : 0<n) (hd : 0<d)
    (degree : ∀ i, (S i).card=d) (common : ∀ i j, S i=S j) :
    let a := ((p+1:ℕ):ℝ)/d
    avg (fun Y : Patterns n p => (conditionalPower S Y-a)^2)/a^2=2*(1-1/(d:ℝ))/(p+1:ℕ) := by
  simpa only [Nat.cast_one,mul_one] using balanced_banks (p := p) S hn hd (by decide : 0<1)
    degree (fun _ => (0:Fin 1)) (by intro i; simp) (by intro i j; rw [common i j]; simp [degree])
end
end Cue.Routing
