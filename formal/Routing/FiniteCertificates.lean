module
public import Routing.FiniteReadout
public import Routing.GramLimit
@[expose] public section
namespace Cue.Routing
open Finset Real
noncomputable section
variable {n p : ℕ}

theorem smallest_sum (D : Fin n → ℝ) (B F : Finset (Fin n)) (eq : B.card=F.card)
    (ordered : ∀ i∈B, ∀ j∉B, D i ≤ D j) : ∑ i ∈ B, D i ≤ ∑ j ∈ F, D j := by
  let A := B\F
  let C := F\B
  have hA := card_sdiff_add_card_inter B F
  have hC := card_sdiff_add_card_inter F B
  rw [inter_comm F B] at hC
  have hc : Fintype.card A=Fintype.card C := by simp only [Fintype.card_coe,A,C]; omega
  let e := Fintype.equivOfCardEq hc
  have h : (∑ i : A, D i) ≤ ∑ j : C, D j := by
    rw [← e.sum_comp (fun j : C => D j)]
    exact sum_le_sum fun i _ => ordered _ (mem_sdiff.mp i.property).1 _ (mem_sdiff.mp (e i).property).2
  rw [Finset.sum_coe_sort A D,Finset.sum_coe_sort C D] at h
  have e₁ := sum_union (disjoint_sdiff_inter B F) (f := D)
  have e₂ := sum_union (disjoint_sdiff_inter F B) (f := D)
  rw [sdiff_union_inter] at e₁ e₂
  rw [inter_comm F B] at e₂
  dsimp only [A,C] at h
  linarith

theorem sorted_shell (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n) (B : Finset (Fin n))
    (hb : 0<B.card) (rank : ∀ i∈B, ∀ j∉B, actualMargin w S g z i≤actualMargin w S g z j) :
    let C := (∑ i ∈ B, actualMargin w S g z i)-((p+2:ℕ):ℝ)/n*B.card^2
    0<C → (∀ t, (defects z t).card=B.card → 2*C≤H w S g t-H w S g z) ∧
    (∀ t, Relation.ReflTransGen (Step w S g) z t → (defects z t).card<B.card) := by
  intro c hc
  have shell (t) (h : (defects z t).card=B.card) : 2*c≤H w S g t-H w S g z := by
    have hh := finite_shell_energy w S g z t
    dsimp only at hh
    rw [h] at hh
    have lo := smallest_sum _ B _ h.symm rank
    dsimp [c]; linarith
  exact ⟨shell,fun t path => reachable_inside w S g z hb (fun u h => by linarith [shell u h]) path⟩

def flipVector (w : Disorder n p) (z t : Spins n) : Space (p+2) :=
  (bankMap w.1 Finset.univ).adjoint (vec (supportedFlip z t))

theorem actual_energy (w : Disorder n p) (S : Mask n) (g : ℝ) (z t : Spins n) :
    (H w S g t-H w S g z)/2 = (∑ i ∈ defects z t, actualMargin w S g z i) - ‖flipVector w z t‖^2/n := by
  let u := supportedFlip z t
  have pair (v : Fin n → ℝ) : Cue.pair u v = ∑ i ∈ defects z t, values z i*v i := by
    simp [u,Cue.pair,defects,supportedFlip,sum_filter,ite_mul]
  have he := Cue.flip_energy _ (feedback_symm w) (fun i => g*field w S i) (values z) u
  dsimp only [u] at he
  rw [← state_decomposition] at he
  change H w S g t-H w S g z=2*(Cue.pair u _+Cue.pair u _-Cue.pair u _) at he
  rw [he,response_energy]
  rw [pair,pair]
  simp only [actualMargin,mul_add,sum_add_distrib,flipVector,u,div_eq_inv_mul]
  ring

/-- A positive quadratic certificate on the free spins proves uniqueness in that fiber.
U may use conservative integer upper bounds on reciprocal aligned fields. -/
theorem rounded_ground (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n) (free : Finset (Fin n))
    (U : Fin n → ℤ) {M : ℝ} (hM : 0<M) (hn : 0<n)
    (hd : ∀ i∈free, 0<actualMargin w S g z i)
    (rounding : ∀ i∈free, M≤(U i:ℝ)*actualMargin w S g z i)
    (pos : ∀ v : Space (p+2), v≠0 →
      (∑ i ∈ free, (U i:ℝ)*((bankMap w.1 Finset.univ v) i)^2) < n*M*‖v‖^2) :
    ∀ t, defects z t ⊆ free → t≠z → H w S g z < H w S g t := by
  intro t support neq
  let D := actualMargin w S g z
  let F := defects z t
  let A := bankMap w.1 Finset.univ
  let u := vec (supportedFlip z t)
  let v := flipVector w z t
  have neF : F.Nonempty := by
    by_contra! empty
    apply neq; funext i
    by_contra h
    have hi : i∈F := mem_filter.mpr ⟨mem_univ _,h⟩
    simp [empty] at hi
  have tot : 0<∑ i ∈ F, D i := sum_pos (fun i h => hd i (support h)) neF
  have en := actual_energy w S g z t
  change (_-_)/2=(∑ i ∈ F, D i)-‖v‖^2/n at en
  by_cases zero : v=0
  · simp only [zero,norm_zero,zero_pow (by decide : 2≠0),zero_div,sub_zero] at en; linarith
  let x := (n:ℝ)⁻¹ • v
  have nx : x≠0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')) zero
  have ss := pos x nx
  have each (i) (hi : i∈free) : 2*M*u i*(A x i) ≤ M*D i*(u i)^2+(U i:ℝ)*(A x i)^2 := by
    have db := hd i hi
    have rr := rounding i hi
    change 0<D i at db
    change M≤(U i:ℝ)*D i at rr
    apply le_of_mul_le_mul_left (a := D i) _ db
    nlinarith only [mul_nonneg hM.le (sq_nonneg (D i*u i-A x i)),mul_le_mul_of_nonneg_right rr (sq_nonneg (A x i))]
  have sum := sum_le_sum each
  have vanish (i) (hi : i∉F) : u i=0 := support_vanish t z i hi
  have lhs : (∑ i ∈ free, 2*M*u i*(A x i))=2*M*inner ℝ u (A x) := by
    simp only [mul_assoc,mul_sum,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    rw [← sum_subset (subset_univ free) (fun i _ hi => by rw [vanish i (fun h => hi (support h))]; ring)]
    apply sum_congr rfl
    intro; intro; ring
  have rhs : (∑ i ∈ free, M*D i*(u i)^2)=M*(∑ i ∈ F, D i) := by
    rw [← sum_subset support (fun i _ hi => by rw [vanish i hi]; ring),mul_sum]
    apply sum_congr rfl
    intro i hi
    have hbit : t i≠z i := (mem_filter.mp hi).2
    have us : u i=sign (z i) := by simp [u,vec,supportedFlip,hbit,values]
    rw [us,sq,sign_sq,mul_one]
  rw [lhs,sum_add_distrib,rhs] at sum
  rw [← ContinuousLinearMap.adjoint_inner_left] at sum
  change 2*M*inner ℝ v x ≤ _ at sum
  have dot : inner ℝ v x=(n:ℝ)⁻¹*‖v‖^2 := by rw [show x=(n:ℝ)⁻¹ • v from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [dot] at sum
  have norm : ‖x‖^2=((n:ℝ)⁻¹)^2*‖v‖^2 := by simp [x,norm_smul,mul_pow]
  rw [norm,show (n:ℝ)*M*(((n:ℝ)⁻¹)^2*‖v‖^2)=M*((n:ℝ)⁻¹*‖v‖^2) by field_simp] at ss
  have strict : M*(‖v‖^2/n)<M*(∑ i ∈ F, D i) := by
    dsimp only [A] at sum; rw [div_eq_inv_mul]; linarith
  have h := lt_of_mul_lt_mul_left strict hM.le
  linarith
end
end Cue.Routing
