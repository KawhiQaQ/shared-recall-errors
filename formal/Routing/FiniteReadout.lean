module
public import Routing.Dynamics
public import Routing.Transfer
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section
variable {n p : ℕ}

/-- The bit comparator stays silent exactly on double errors when the common
binary reference is wrong in both copies. -/
theorem silent_sites (z s t : Spins n) :
    (univ.filter fun i => s i = t i ∧ s i ≠ z i) = defects z s ∩ defects z t := by
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_inter,defects]
  cases s i <;> cases t i <;> cases z i <;> decide

theorem silent_rate (A B : Finset (Fin n)) :
    ((A ∩ B).card:ℝ)/n = (((A.card:ℝ)+B.card)/(2*n))*share A B := by
  by_cases h : (A.card:ℝ)+B.card=0
  · have ha : (A.card:ℝ)=0 := by linarith [show (0:ℝ) ≤ B.card by positivity]
    have he : A=∅ := card_eq_zero.mp (by exact_mod_cast ha)
    simp [he,share]
  · unfold share
    field_simp

theorem rival_silent_difference (y z s t : Spins n) :
    |(((defects y s ∩ defects y t).card:ℝ) - (defects y z).card)| ≤
      ((defects z s).card:ℝ) + (defects z t).card := by
  have d (v : Spins n) : symCount (defects y v) (defects y z) = (defects z v).card := by
    unfold symCount
    congr 2
    ext i
    simp only [defects,mem_filter,mem_union,mem_sdiff,mem_univ,true_and]
    cases v i <;> cases y i <;> cases z i <;> decide
  simpa only [inter_self,d] using
    card_inter_deviation (defects y s) (defects y t) (defects y z) (defects y z)

def actualMargin (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n) (i : Fin n) :=
  values z i * (Cue.applyK (feedback w) (values z) i + g*field w S i)

/-- Sample-wise lower bound for every configuration on a shell.
Taking the smallest m aligned margins gives a computable uniform bound. -/
theorem finite_shell_energy (w : Disorder n p) (S : Mask n) (g : ℝ) (z s : Spins n) :
    let F := defects z s
    (∑ i ∈ F, actualMargin w S g z i) - ((p+2:ℕ):ℝ)/n*(F.card:ℝ)^2
      ≤ (H w S g s-H w S g z)/2 := by
  let F := defects z s
  let u := supportedFlip z s
  let C := ((p+2:ℕ):ℝ)/n
  have restrict (v : Fin n → ℝ) : Cue.pair u v = ∑ i ∈ F, values z i*v i := by
    unfold Cue.pair
    simp [u,F,defects,supportedFlip,sum_filter,ite_mul]
  have unitabs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  have boundJ (i j : Fin n) : |feedback w i j| ≤ C := by
    unfold feedback C
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul,unitabs,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]
  have decomp (i : Fin n) : Cue.applyK (feedback w) u i =
      ∑ j ∈ F, feedback w i j * values z j := by
    unfold Cue.applyK
    simp [u,F,defects,supportedFlip,sum_filter,mul_ite]
  have response : Cue.pair u (Cue.applyK (feedback w) u) ≤ C*(F.card:ℝ)^2 := by
    rw [restrict]
    calc
      _ = ∑ i ∈ F, ∑ j ∈ F, values z i*(feedback w i j * values z j) := by
        simp_rw [decomp,mul_sum]
      _ ≤ ∑ _i ∈ F, ∑ _j ∈ F, C := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        apply (le_abs_self _).trans
        simpa only [abs_mul,values,unitabs,one_mul,mul_one] using boundJ i j
      _ = _ := by simp; ring
  have he := Cue.flip_energy _ (feedback_symm w) (fun i => g*field w S i) (values z) u
  dsimp only [u] at he
  rw [← state_decomposition] at he
  change H w S g s-H w S g z = 2*(Cue.pair u _ + Cue.pair u _ - Cue.pair u _) at he
  have lin : (∑ i ∈ F, actualMargin w S g z i) =
      Cue.pair u (Cue.applyK (feedback w) (values z)) + Cue.pair u (fun i => g*field w S i) := by
    simp_rw [restrict,actualMargin,mul_add,sum_add_distrib]
  change (∑ i ∈ F, actualMargin w S g z i) - C*(F.card:ℝ)^2 ≤ _
  rw [lin,he]
  linarith

/-- A path of energy-lowering one-bit moves cannot cross a higher-energy shell. -/
theorem reachable_inside (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n)
    {m : ℕ} (hm : 0 < m) (shell : ∀ t, (defects z t).card=m → H w S g z < H w S g t)
    {s : Spins n} (path : Relation.ReflTransGen (Step w S g) z s) :
    (defects z s).card < m := by
  have both : H w S g s ≤ H w S g z ∧ (defects z s).card < m := by
    induction path with
    | refl => simpa [defects] using hm
    | @tail v t _ step ih =>
      obtain ⟨⟨i,rfl⟩,down⟩ := step
      have hd := down.le.trans ih.1
      refine ⟨hd,?_⟩
      have sub : defects z (flip v i) ⊆ insert i (defects z v) := by
        intro j hj
        by_cases eq : j=i
        · exact mem_insert.mpr (.inl eq)
        · apply mem_insert_of_mem
          have hx : flip v i j ≠ z j := (mem_filter.mp hj).2
          exact mem_filter.mpr ⟨mem_univ _,by simpa [flip,Function.update_of_ne eq] using hx⟩
      have plus := (card_le_card sub).trans (card_insert_le i _)
      by_contra! hn
      have prev := ih.2
      have eq : (defects z (flip v i)).card=m := by omega
      exact (not_lt_of_ge hd) (shell _ eq)
  exact both.2

/-- Every state reached from z is strictly inside the certified shell, for
any sequence of legal flips. The hypothesis is checked by sorting the margins. -/
theorem finite_trapping (w : Disorder n p) (S : Mask n) (g : ℝ) (z : Spins n)
    {m : ℕ} (hm : 0 < m)
    (test : ∀ F : Finset (Fin n), F.card = m →
      ((p+2:ℕ):ℝ)/n*(m:ℝ)^2 < ∑ i ∈ F, actualMargin w S g z i)
    {s : Spins n} (path : Relation.ReflTransGen (Step w S g) z s) :
    (defects z s).card < m := by
  apply reachable_inside w S g z hm _ path
  intro t eq
  have budget := test _ eq
  have bound := finite_shell_energy w S g z t
  dsimp only at bound
  rw [eq] at bound
  linarith

end
end Cue.Routing
