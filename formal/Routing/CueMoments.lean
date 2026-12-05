module
public import Routing.Dynamics
@[expose] public section
open Finset
namespace Cue.Routing
noncomputable section

variable {n p : ℕ}
abbrev Index (n p : ℕ) := Fin (p+2) × Fin n

/-- Uniform conditional expectation over the input pattern bank, at fixed output bank. -/
def inputMean (f : Patterns n p → ℝ) : ℝ := (∑ Y, f Y) / Fintype.card (Patterns n p)

private def toggle (a : Index n p) (Y : Patterns n p) : Patterns n p := fun j m =>
  if (m,j) = a then !(Y j m) else Y j m

private def toggleEquiv (a : Index n p) : Patterns n p ≃ Patterns n p where
  toFun := toggle a
  invFun := toggle a
  left_inv := by intro Y; funext j m; by_cases h : (m,j) = a <;> simp [toggle,h]
  right_inv := by intro Y; funext j m; by_cases h : (m,j) = a <;> simp [toggle,h]

theorem inputMean_const (v : ℝ) : inputMean (n := n) (p := p) (fun _ => v) = v := by
  simp [inputMean]

theorem inputMean_sum {β : Type*} (A : Finset β) (f : β → Patterns n p → ℝ) :
    inputMean (fun Y => ∑ a ∈ A, f a Y) = ∑ a ∈ A, inputMean (f a) := by
  unfold inputMean
  rw [sum_comm, sum_div]

theorem inputMean_mul (v : ℝ) (f : Patterns n p → ℝ) :
    inputMean (fun Y => v*f Y) = v*inputMean f := by
  unfold inputMean
  rw [← mul_sum,mul_div_assoc]

private theorem mean_cancel (a : Index n p) (f : Patterns n p → ℝ)
    (hf : ∀ Y, f (toggle a Y) = -f Y) : inputMean f = 0 := by
  have h := (toggleEquiv a).sum_comp f
  change ∑ Y, f (toggle a Y) = ∑ Y, f Y at h
  simp_rw [hf,sum_neg_distrib] at h
  have hz : ∑ Y, f Y = 0 := by linarith
  simp [inputMean,hz]

def bit (Y : Patterns n p) (a : Index n p) := sign (Y a.2 0)*sign (Y a.2 a.1)

private theorem sign_not (v : Bool) : sign (!v) = -sign v := by cases v <;> norm_num [sign]

private theorem bit_toggle (a b : Index n p) (ha : a.1 ≠ 0) (Y : Patterns n p) :
    bit (toggle a Y) b = if b=a then -bit Y b else bit Y b := by
  have h0 : ((0:Fin (p+2)),b.2) ≠ a := by intro h; exact ha (congrArg Prod.fst h).symm
  unfold bit toggle
  rw [ite_eq_right h0]
  by_cases hb : b = a <;> simp [hb,sign_not]

theorem bit_centered (a : Index n p) (ha : a.1 ≠ 0) : inputMean (fun Y => bit Y a) = 0 := by
  apply mean_cancel a
  intro Y
  simp [bit_toggle _ _ ha]

theorem bit_orthogonal (a b : Index n p) (ha : a.1 ≠ 0) :
    inputMean (fun Y => bit Y a*bit Y b) = if a=b then 1 else 0 := by
  split_ifs with hab
  · subst b
    have h (Y : Patterns n p) : bit Y a*bit Y a = 1 := by
      unfold bit
      rw [show ∀ x y : ℝ, x*y*(x*y)=(x*x)*(y*y) by intros; ring,sign_sq,sign_sq,one_mul]
    simp_rw [h]
    apply inputMean_const
  · apply mean_cancel a
    intro Y
    simp [bit_toggle _ _ ha,Ne.symm hab]

def support (M : Finset (Fin n)) : Finset (Index n p) := (univ.erase 0) ×ˢ M

def coeffAt (X : Patterns n p) (i : Fin n) (a : Index n p) : ℝ := sign (X i a.1)

def rawNoise (X : Patterns n p) (i : Fin n) (M : Finset (Fin n)) (Y : Patterns n p) : ℝ :=
  ∑ a ∈ support M, coeffAt X i a * bit Y a

/-- Connect the signed sum explicitly to the finite model's clamped field. -/
theorem field_split (X Y : Patterns n p) (S : Mask n) (i : Fin n) (hd : (S i).Nonempty) :
    field (X,Y) S i = sign (X i 0) + rawNoise X i (S i) Y / (S i).card := by
  have hcard : ((S i).card:ℝ) ≠ 0 := by exact_mod_cast hd.card_pos.ne'
  unfold field rawNoise support
  rw [sum_product, ← sum_erase_add _ _ (mem_univ (0 : Fin (p+2)))]
  simp only [coeffAt,bit,sign_sq,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [← mul_sum]
  field_simp
  ring

theorem rawNoise_centered (X : Patterns n p) (i : Fin n) (M : Finset (Fin n)) :
    inputMean (rawNoise X i M) = 0 := by
  unfold rawNoise
  rw [inputMean_sum]
  apply sum_eq_zero
  intro a ha
  rw [inputMean_mul,bit_centered a (mem_erase.mp (mem_product.mp ha).1).1,mul_zero]

/-- The exact conditional covariance for a pair of row menus, before the 1/d factors. -/
theorem rawNoise_covariance (X : Patterns n p) (i : Fin n) (M N : Finset (Fin n)) :
    inputMean (fun Y => rawNoise X i M Y * rawNoise X i N Y) = ((p+1:ℕ):ℝ)*(M ∩ N).card := by
  let c := coeffAt X i
  have h (Y : Patterns n p) : rawNoise X i M Y * rawNoise X i N Y =
      ∑ a ∈ support M, ∑ b ∈ support N, (c a*c b)*(bit Y a*bit Y b) := by
    unfold rawNoise
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    dsimp [c]
    ring
  simp_rw [h]
  rw [inputMean_sum]
  have hr (a : Index n p) (ha : a ∈ support M) :
      inputMean (fun Y => ∑ b ∈ support N, (c a*c b)*(bit Y a*bit Y b)) =
      if a ∈ support N then 1 else 0 := by
    rw [inputMean_sum]
    have ha0 := (mem_erase.mp (mem_product.mp ha).1).1
    simp_rw [inputMean_mul,bit_orthogonal a _ ha0,mul_ite,mul_one,mul_zero]
    simp [c,coeffAt,sign_sq]
  rw [sum_congr rfl hr, sum_boole,filter_mem_eq_inter]
  rw [support,support,product_inter_product,inter_self,card_product]
  simp


/-- Exact product law of all non-clamped input signs after multiplication by
the clamped column. It also applies to several output rows sharing inputs. -/
theorem bit_product_mean {K : Type*} [RCLike K] (A : Finset (Index n p))
    (f : Index n p → ℝ → K) (hA : ∀ a ∈ A, a.1 ≠ 0) :
    (∑ Y : Patterns n p, ∏ a ∈ A, f a (bit Y a)) / (Fintype.card (Patterns n p):K) =
      ∏ a ∈ A, (f a 1+f a (-1))/2 := by
  classical
  have card0 : (Fintype.card (Patterns n p):K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have ha0 := hA a (mem_insert_self a A)
    let V := fun Y : Patterns n p => ∏ b ∈ A, f b (bit Y b)
    have hi := ih (fun b hb => hA b (mem_insert_of_mem hb))
    have hV (Y : Patterns n p) : V (toggle a Y) = V Y := by
      apply prod_congr rfl
      intro b hb
      have hba : b ≠ a := fun he => ha (he ▸ hb)
      simp [bit_toggle _ _ ha0,hba]
    let G := fun Y : Patterns n p => f a (bit Y a)*V Y
    have hg := (toggleEquiv a).sum_comp G
    change ∑ Y, G (toggle a Y) = ∑ Y, G Y at hg
    have hsum (Y : Patterns n p) : G Y + G (toggle a Y) = (f a 1+f a (-1))*V Y := by
      dsimp only [G]
      rw [hV,bit_toggle _ _ ha0,ite_eq_left rfl,← add_mul]
      have hb : bit Y a = 1 ∨ bit Y a = -1 := by
        unfold bit
        cases Y a.2 0 <;> cases Y a.2 a.1 <;> norm_num [sign]
      rcases hb with h|h <;> simp [h,add_comm]
    have both : (∑ Y, G Y)+(∑ Y, G Y) = (f a 1+f a (-1))*∑ Y, V Y := by
      calc
        _ = (∑ Y, G Y)+(∑ Y, G (toggle a Y)) := by rw [hg]
        _ = _ := by rw [← sum_add_distrib]; simp_rw [hsum]; rw [← mul_sum]
    simp only [prod_insert ha]
    rw [← hi]
    change (∑ Y, G Y)/_ = _*((∑ Y, V Y)/_)
    field_simp [card0]
    linear_combination both

/-- The finite characteristic function for every scalar projection of the
input noise; repeated coordinates must be combined into their single weight. -/
theorem bit_characteristic (A : Finset (Index n p)) (c : Index n p → ℝ)
    (ha : ∀ a ∈ A, a.1 ≠ 0) :
    (∑ Y : Patterns n p, Complex.exp (Complex.I * (∑ a ∈ A, (c a*bit Y a:ℝ):ℝ))) /
      (Fintype.card (Patterns n p):ℂ) = ∏ a ∈ A, (Real.cos (c a):ℂ) := by
  let f := fun a (x : ℝ) => Complex.exp (Complex.I*(c a*x:ℝ))
  have he (Y : Patterns n p) :
      Complex.exp (Complex.I * (∑ a ∈ A, (c a*bit Y a:ℝ):ℝ)) = ∏ a ∈ A, f a (bit Y a) := by
    simp [f,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
  simp_rw [he]
  rw [bit_product_mean A f ha]
  apply prod_congr rfl
  intro a _
  simp [f,Complex.cos,mul_comm]


end
end Cue.Routing
