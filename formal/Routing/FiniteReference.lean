module
public import Routing.Binomial
@[expose] public section
namespace Cue.Routing
open Finset
noncomputable section
variable {n p : ℕ}

def signInt (b : Bool) : ℤ := if b then 1 else -1
def rowGauge (X : Patterns n p) (i : Fin n) (z : Bool) (a : Index n p) : Bool := decide (z=X i a.1)
def cutoff (a b d m : ℕ) (σ : ℤ) := ((a:ℤ)*(m-σ*d)-b*d-1)/(2*a)

theorem cutoff_iff (a b d m k : ℕ) (σ : ℤ) (ha : 0<a) (hb : 0<b) (hd : 0<d) :
    (1+(a:ℝ)/b*((σ:ℝ)+(2*k-m)/d)<0) ↔ (k:ℤ)≤cutoff a b d m σ := by
  have hi : 0 < (2:ℤ)*a := by positivity
  rw [cutoff,Int.le_ediv_iff_mul_le hi]
  have equ : (k:ℤ)*(2*a) ≤ a*(m-σ*d)-b*d-1 ↔ (b:ℤ)*d+a*(σ*d+2*k-m)<0 := by
    have eq : (a:ℤ)*(m-σ*d)-b*d-(k:ℤ)*(2*a) = -((b:ℤ)*d+a*(σ*d+2*k-m)) := by ring
    omega
  rw [equ]
  have nr : 0<(b:ℝ)*d := by positivity
  rw [← mul_lt_mul_iff_right₀ nr,mul_zero]
  have eq : ((b:ℝ)*d)*(1+(a:ℝ)/b*((σ:ℝ)+(2*k-m)/d)) = (b:ℝ)*d+a*((σ:ℝ)*d+2*k-m) := by field_simp; ring
  rw [eq]
  norm_cast

def rowCount (X Y : Patterns n p) (i : Fin n) (z : Bool) (M : Finset (Fin n)) :=
  ((support M).filter (fairPositive (rowGauge X i z) Y)).card

theorem signed_row (X Y : Patterns n p) (i : Fin n) (z : Bool) (M : Finset (Fin n)) :
    sign z*rawNoise X i M Y = 2*(rowCount X Y i z M:ℝ)-((p+1:ℕ):ℝ)*M.card := by
  let U := support (p := p) M
  have each (a : Index n p) : sign z*(coeffAt X i a*bit Y a) =
      2*(if fairPositive (rowGauge X i z) Y a then (1:ℝ) else 0)-1 := by
    rcases a with ⟨m,j⟩
    cases hz : z <;> cases hx : X i m <;> cases h₁ : Y j 0 <;> cases h₂ : Y j m <;>
      norm_num [sign,coeffAt,bit,fairPositive,rowGauge,hz,hx,h₁,h₂]
  unfold rawNoise
  rw [mul_sum,sum_congr rfl (fun a _ => each a),sum_sub_distrib,← mul_sum,sum_boole]
  simp [rowCount,support]

theorem reference_row_cut {a b d : ℕ} (X Y : Patterns n p) (S : Mask n) (i : Fin n) (z : Spins n)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (degree : (S i).card=d) :
    i ∈ predicted z (X,Y) S ((a:ℝ)/b) ↔
      (rowCount X Y i (z i) (S i):ℤ) ≤ cutoff a b d ((p+1)*d) (signInt (z i)*signInt (X i 0)) := by
  have e (b : Bool) : (signInt b:ℝ)=sign b := by cases b <;> norm_num [signInt,sign]
  rw [← cutoff_iff _ _ _ _ _ _ ha hb hd]
  simp only [predicted,mem_filter,mem_univ,true_and,Int.cast_mul,e,Nat.cast_mul]
  rw [field_split _ _ _ _ (card_pos.mp (degree ▸ hd)),degree]
  have h := signed_row X Y i (z i) (S i)
  rw [degree] at h
  rw [show (a:ℝ)/b*sign (z i)*(sign (X i 0)+rawNoise X i (S i) Y/d) =
      (a:ℝ)/b*(sign (z i)*sign (X i 0)+(sign (z i)*rawNoise X i (S i) Y)/d) by ring,h]

theorem binAvg_mul (k : ℕ) (c : ℝ) (f : ℕ → ℝ) : binAvg k (fun i => c*f i) = c*binAvg k f := by
  unfold binAvg
  simp_rw [mul_left_comm _ c,← mul_sum,mul_div_assoc]

private theorem independent_cut (k : ℕ) (T : ℤ) (r : ℕ) :
    binAvg k (fun j => binAvg k (fun l => if (r:ℤ)+j≤T ∧ (r:ℤ)+l≤T then (1:ℝ) else 0)) =
      binCDF k (T-r)^2 := by
  let f := fun j : ℕ => if (j:ℤ)≤T-r then (1:ℝ) else 0
  have eq (j l : ℕ) : (if (r:ℤ)+j≤T ∧ (r:ℤ)+l≤T then (1:ℝ) else 0) = f l*f j := by
    dsimp [f]; split_ifs <;> norm_num at * <;> omega
  have inner (j) : binAvg k (fun l => f l*f j)=f j*binCDF k (T-r) := by
    simp_rw [mul_comm _ (f j)]; exact binAvg_mul _ _ _
  simp_rw [eq,inner,mul_comm _ (binCDF k (T-r))]
  rw [binAvg_mul,sq]
  rfl

/-- Exact conditional two-mask probability, including thresholds on atoms and identical masks. -/
theorem finite_joint_reference (X : Patterns n p) (S T : Mask n) (i : Fin n) (z : Spins n)
    {a b d : ℕ} (ha : 0<a) (hb : 0<b) (hd : 0<d) (hS : (S i).card=d) (hT : (T i).card=d) :
    let m := (p+1)*d
    let ℓ := (p+1)*(S i∩T i).card
    let t := cutoff a b d m (signInt (z i)*signInt (X i 0))
    avg (fun Y : Patterns n p => if i ∈ predicted z (X,Y) S ((a:ℝ)/b) ∧ i ∈ predicted z (X,Y) T ((a:ℝ)/b) then (1:ℝ) else 0)
      = binAvg ℓ (fun r => binCDF (m-ℓ) (t-r)^2) := by
  let U := support (p := p) (S i)
  let V := support (p := p) (T i)
  let M := (p+1)*d
  let ℓ := (p+1)*(S i∩T i).card
  let t := cutoff a b d M (signInt (z i)*signInt (X i 0))
  let A := U∩V
  let B := U\V
  let C := V\U
  let b' := rowGauge X i (z i)
  have ab : Disjoint A B := (disjoint_sdiff_inter _ _).symm
  have ac : Disjoint A C := by dsimp only [A,C]; rw [inter_comm]; exact (disjoint_sdiff_inter _ _).symm
  have bc : Disjoint B C := by apply Finset.disjoint_left.mpr; intro u hu hv; exact (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1
  have nz (u) (h : u∈A∪B∪C) : u.1≠0 := by
    have sub (W : Finset (Fin n)) {v : Index n p} (hh : v∈support W) := (mem_erase.mp (mem_product.mp hh).1).1
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact sub _ (mem_inter.mp h).1
      · exact sub _ (mem_sdiff.mp h).1
    · exact sub _ (mem_sdiff.mp h).1
  have ca : A.card=ℓ := by simp [A,ℓ,U,V,support,product_inter_product]
  have cb : B.card=M-ℓ := by
    have hh := card_sdiff_add_card_inter U V
    have hU : U.card=M := by simp [U,M,support,hS]
    change B.card+A.card=U.card at hh
    omega
  have cc : C.card=M-ℓ := by
    have hh := card_sdiff_add_card_inter V U
    rw [inter_comm] at hh
    have hV : V.card=M := by simp [V,M,support,hT]
    change C.card+A.card=V.card at hh
    omega
  let W := fun (s : Finset (Index n p)) (Y : Patterns n p) => s.filter (fairPositive b' Y)
  have split (Y) (J K : Finset (Index n p)) :
      (W J Y).card=(W (J∩K) Y).card+(W (J\K) Y).card := by
    rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (disjoint_sdiff_inter J K).symm)]
    rw [show W (J∩K) Y ∪ W (J\K) Y = W J Y by dsimp [W]; rw [← filter_union,union_comm,sdiff_union_inter]]
  have e1 (Y) : rowCount X Y i (z i) (S i)=(W A Y).card+(W B Y).card := split Y U V
  have e2 (Y) : rowCount X Y i (z i) (T i)=(W A Y).card+(W C Y).card := by
    change (W V Y).card=_
    simpa only [A,C,inter_comm V U] using split Y V U
  have h := three_counts A B C b' ab ac bc nz (fun r j l => if (r:ℤ)+j≤t ∧ (r:ℤ)+l≤t then (1:ℝ) else 0)
  change avg (fun Y => if _ ∧ _ then (1:ℝ) else 0)=_
  simp_rw [reference_row_cut X _ S i z ha hb hd hS,reference_row_cut X _ T i z ha hb hd hT,e1,e2,Nat.cast_add]
  rw [ca,cb,cc] at h
  simpa only [W,t,M,ℓ,independent_cut] using h
end
end Cue.Routing
