module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Real Finset Set
noncomputable section
namespace Response.SAT.Reflection

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ

def Coeff.eval (p : Coeff) (x : ℝ) := p.a*x^2+p.b*x+p.c
def Coeff.step (p : Coeff) (r : ℤ) : Coeff := ⟨r*p.a,r*p.b+2*p.a,r*p.c+p.b⟩

theorem Coeff.deriv (p : Coeff) (r : ℤ) (x : ℝ) :
    HasDerivAt (fun t => p.eval t * exp (t*r)) ((p.step r).eval x * exp (x*r)) x := by
  have he := ((((hasDerivAt_pow 2 x).const_mul (p.a:ℝ)).add
    ((hasDerivAt_id' x).const_mul (p.b:ℝ))).add_const (p.c:ℝ)).mul
      ((hasDerivAt_id' x).mul_const (r:ℝ)).exp
  unfold eval step
  convert he using 1
  simp only [Pi.add_apply]
  push_cast
  ring

structure Jet where
  p : Coeff
  q : Coeff
  r : Coeff

namespace Jet

def eval (J : Jet) (x : ℝ) :=
  J.p.eval x * exp (x*0) + J.q.eval x * exp (x*1) + J.r.eval x * exp (x*2)
def step (J : Jet) : Jet := ⟨J.p.step 0,J.q.step 1,J.r.step 2⟩
def zero (J : Jet) := J.p.c+J.q.c+J.r.c
def route (J : Jet) : ℕ → Jet
  | 0 => J
  | n+1 => route J.step n

def poly (J : Jet) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, ((J.route i).zero:ℝ)*x^i/i.factorial

theorem derivative (J : Jet) (x : ℝ) : HasDerivAt J.eval (J.step.eval x) x := by
  simpa only [eval,step,Int.cast_zero,Int.cast_one,Int.cast_ofNat] using!
    ((J.p.deriv 0 x).add (J.q.deriv 1 x)).add (J.r.deriv 2 x)

theorem poly_deriv (J : Jet) (n : ℕ) (x : ℝ) :
    HasDerivAt (J.poly (n+1)) (J.step.poly n x) x := by
  unfold poly
  simp only [sum_range_succ',route,pow_zero,mul_one,Nat.factorial_zero,
    Nat.cast_one,div_one]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pow (i+1) x).const_mul ((J.step.route i).zero:ℝ)).div_const
    ((i+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem lower (n : ℕ) (J : Jet) (hh : ∀ t : ℝ, 0 ≤ t → 0 ≤ (J.route n).eval t)
    {x : ℝ} (hx : 0 ≤ x) : J.poly n x ≤ J.eval x := by
  induction n generalizing J x with
  | zero => simpa [poly,route] using hh x hx
  | succ n ih =>
    let f := fun t => J.eval t - J.poly (n+1) t
    have h (t) : HasDerivAt f (J.step.eval t-J.step.poly n t) t :=
      (J.derivative t).sub (J.poly_deriv n t)
    have hd : Differentiable ℝ f := fun t => (h t).differentiableAt
    have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      hd.continuous.continuousOn hd.differentiableOn (by
        intro t ht
        rw [(h t).deriv]
        exact sub_nonneg.mpr (ih J.step hh (interior_subset ht)))
    have hz : f 0 = 0 := by
      simp [f,poly,sum_range_succ',eval,Coeff.eval,route,zero]
    exact sub_nonneg.mp (hz.symm.trans_le (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx))
end Jet
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Jet.lower
