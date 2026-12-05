module
public import Routing.GaussianPair
public import Routing.RowLaw
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set Complex
namespace Cue.Routing
noncomputable section
abbrev FieldPair := WithLp 2 (ℝ × ℝ)

def fieldPair (m A B : ℝ) (w : ℝ×ℝ) : FieldPair :=
  WithLp.toLp 2 (m-A*w.2-B*w.1,m-A*w.2+B*w.1)

def pairLaw (m A B : ℝ) : ProbabilityMeasure FieldPair :=
  ⟨(normal.prod normal).map (fieldPair m A B),inferInstance⟩

theorem normal_fourier (a : ℝ) : (∫ t, phase (a*t) ∂normal) = (Real.exp (-(a^2)/2):ℝ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply_real] at h
  simpa [phase,mul_comm,Complex.ofReal_exp,neg_div] using h

theorem pairLaw_char (m A B : ℝ) (t : FieldPair) :
    let x := (WithLp.ofLp t).1
    let y := (WithLp.ofLp t).2
    charFun (pairLaw m A B) t = phase (m*(x+y))*
      (Real.exp (-((B*(y-x))^2+(A*(x+y))^2)/2):ℝ) := by
  let x := (WithLp.ofLp t).1
  let y := (WithLp.ofLp t).2
  have trans (w : ℝ×ℝ) : inner ℝ (fieldPair m A B w) t =
      m*(x+y)+(B*(y-x))*w.1+(-A*(x+y))*w.2 := by
    unfold fieldPair
    rw [WithLp.prod_inner_apply]
    simp [x,y]
    ring
  rw [charFun_apply]
  change (∫ z : FieldPair, Complex.exp ((inner ℝ z t:ℂ)*Complex.I) ∂(normal.prod normal).map (fieldPair m A B)) = _
  rw [integral_map (by unfold fieldPair; fun_prop) (by fun_prop)]
  have fac (w : ℝ×ℝ) : Complex.exp (↑(inner ℝ (fieldPair m A B w) t)*Complex.I) =
      phase (m*(x+y))*(phase ((B*(y-x))*w.1)*phase ((-A*(x+y))*w.2)) := by
    rw [mul_comm,← phase,trans,phase_add,phase_add,mul_assoc]
  simp_rw [fac]
  rw [integral_const_mul,integral_prod_mul (fun v : ℝ => phase ((B*(y-x))*v)) (fun v : ℝ => phase ((-A*(x+y))*v)),normal_fourier,normal_fourier]
  change _ = phase (m*(x+y)) * _
  congr 1
  rw [← Complex.ofReal_mul,← Real.exp_add]
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  ring

def commonAmplitude (α δ : ℝ) := √(α*(2-δ)/2)
def privateAmplitude (α δ : ℝ) := √(α*δ/2)

theorem pairLaw_char_at_load (m : ℝ) {α δ : ℝ} (hα : 0 ≤ α) (hδ : δ ∈ Icc (0:ℝ) 1) (t : FieldPair) :
    let x := (WithLp.ofLp t).1
    let y := (WithLp.ofLp t).2
    charFun (pairLaw m (commonAmplitude α δ) (privateAmplitude α δ)) t =
      phase (m*(x+y))*(Real.exp (-(α*(x^2+y^2+2*(1-δ)*x*y))/2):ℝ) := by
  rw [pairLaw_char]
  dsimp only [commonAmplitude,privateAmplitude]
  congr 3
  rw [mul_pow,mul_pow,Real.sq_sqrt (by nlinarith [mul_nonneg hα hδ.1]),
    Real.sq_sqrt (by nlinarith [mul_nonneg hα (show 0 ≤ 2-δ by linarith [hδ.2])])]
  ring
end
end Cue.Routing
