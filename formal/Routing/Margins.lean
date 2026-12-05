module
public import Routing.DesignLimit
@[expose] public section
namespace Cue.Routing
open Finset Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

def marginFraction {n p} (f : Family) (w : Disorder n p) (S : Mask n) (g t : ℝ) :=
  ((univ.filter fun i => margin (reference f w) w S g i < t).card:ℝ)/n

def marginMass (f : Family) (g α t : ℝ) :=
  let hi := upperTail (((1+g-t)/g)/√α)
  let lo := upperTail (((1-g-t)/g)/√α)
  match f with
  | .fromRival => (lo+hi)/2
  | _ => hi

theorem margin_lln (D : Designs) (f : Family) {g α : ℝ} (hg : 0 < g) (ha : 0 < α) (t : ℝ) :
    Concentrates (p := D.other α) (fun n w => marginFraction f w (D.first α n) g t) (marginMass f g α t) := by
  let a := (t-1)/g
  have mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hma : (branchLaw f α 0:Measure _).real (coordinateBelow false a) = marginMass f g α t := by
    have e₁ : 1-a=(1+g-t)/g := by dsimp [a]; field_simp; ring
    have e₂ : -1-a=(1-g-t)/g := by dsimp [a]; field_simp; ring
    cases f <;> simp only [branchLaw,marginMass,mixture_real,coordinate_mass _ ha mem,e₁,e₂]
    rw [add_comm]
  have same {n p} (w : Disorder n p) (S : Mask n) : fieldFraction f w S S univ (coordinateBelow false a) = marginFraction f w S g t := by
    unfold marginFraction fieldFraction
    rw [card_univ,Fintype.card_fin]
    congr 2
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,true_and,Finset.mem_univ]
    change _ < (t-1)/g ↔ 1+g*_*_ < t
    rw [lt_div_iff₀ hg]
    dsimp [sitePair,values,coordinate,WithLp.toLp]
    constructor <;> intro h <;> linarith [mul_comm g (sign (reference f w i)*field w S i)]
  have hd : Tendsto (fun n => (D.fanIn α n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (D.fanIn_infty α ha)
  have overlap : Tendsto (fun n => (D.fanIn α n:ℝ)/(D.fanIn α n)) atTop (𝓝 (1-(0:ℝ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hd.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    simp [hn.ne']
  intro ε hε
  have hh := reference_lln f (D.other α) (D.fanIn α) (D.first α) (D.first α) (fun _ => univ)
    (fun n i => (D.degrees α n i).1) (fun n i => (D.degrees α n i).1) (D.fanIn α)
    (fun n i _ => by simpa using (D.degrees α n i).1) ha.le mem hd
    (by simpa using D.load α ha) overlap (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))
    (below_measurable false a) (branch_boundary f ha mem false a) hε
  simpa only [same,hma] using hh

theorem margin_zero (f : Family) (g α : ℝ) : marginMass f g α 0=q α g f := by cases f <;> simp [marginMass,q]

theorem predicted_lln (D : Designs) (f : Family) {g α : ℝ} (hg : 0 < g) (ha : 0 < α) :
    Concentrates (p := D.other α) (fun n w => ((predicted (reference f w) w (D.first α n) g).card:ℝ)/n) (q α g f) := by
  have h := margin_lln D f hg ha 0
  rw [margin_zero] at h
  convert h using 1
  funext n w
  unfold marginFraction predicted
  congr 2

def leastMargin (f : Family) (g : ℝ) : ℝ :=
  match f with
  | .fromRival => 1-g
  | _ => 1+g

theorem lower_mass_le (f : Family) (g α t : ℝ) (hg : 0 < g) :
    marginMass f g α t ≤ upperTail (((leastMargin f g-t)/g)/√α) := by
  have lo := tail_strictAnti.antitone (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (show 1-g-t ≤ 1+g-t by linarith) hg.le) (sqrt_nonneg α))
  cases f with
  | ground | allStable => exact le_rfl
  | fromRival => unfold marginMass leastMargin; linarith

theorem moved_tail {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Tendsto (fun α : ℝ => upperTail ((b+s*α^2)/√α)/upperTail (b/√α)) (𝓝[>] 0) (𝓝 1) := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
  have hA : Tendsto (fun α : ℝ => (s*b)*α) (𝓝[>] 0) (𝓝 0) := by simpa using hid.const_mul (s*b)
  have hh := normal_overshoot (threshold_infty hb) hA
  rw [neg_zero,Real.exp_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with α (ha : 0 < α)
  congr 2
  have he := Real.sq_sqrt ha.le
  field_simp
  rw [he]
  ring

theorem band_relative (f : Family) {g : ℝ} (hg : allowed f g) (s : ℝ) :
    Tendsto (fun α => marginMass f g α (s*α^2)/q α g f) (𝓝[>] 0) (𝓝 1) := by
  let a := (1-g)/g
  let b := (1+g)/g
  have hp := allowed_pos hg
  have hb : 0 < b := div_pos (by linarith) hp
  have high := moved_tail hb (-s/g)
  have eq (m α : ℝ) : (m-s*α^2)/g=m/g+(-s/g)*α^2 := by ring
  cases f with
  | ground | allStable => simpa only [marginMass,q,eq,b] using high
  | fromRival =>
    have ha : 0 < a := coeff_pos hg
    have low := moved_tail ha (-s/g)
    let x := fun α : ℝ => upperTail ((a+(-s/g)*α^2)/√α)/upperTail (a/√α)
    let y := fun α : ℝ => upperTail ((b+(-s/g)*α^2)/√α)/upperTail (b/√α)
    let w := fun α : ℝ => upperTail (b/√α)/upperTail (a/√α)
    have hw : Tendsto w (𝓝[>] 0) (𝓝 0) := faster_tail ha ((div_lt_div_iff_of_pos_right hp).mpr (by linarith))
    have hn : Tendsto (fun α => x α+w α*y α) (𝓝[>] 0) (𝓝 (1+0*1)) := low.add (hw.mul high)
    have hd : Tendsto (fun α => 1+w α) (𝓝[>] 0) (𝓝 (1+0)) := tendsto_const_nhds.add hw
    have hh := hn.div hd (show (1:ℝ)+0≠0 by norm_num)
    simp only [zero_mul,add_zero,div_one] at hh
    apply hh.congr' (.of_forall fun α => ?_)
    change (x α+w α*y α)/(1+w α) = _
    simp only [marginMass,q,eq]
    dsimp [x,y,w,a,b]
    field_simp [(tail_pos _).ne']
end
end Cue.Routing
