module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Response.Regular.LocalLimit
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section

noncomputable section
namespace Response.Regular

variable {B Ω : Type*} [Fintype Ω] [DecidableEq B] {d : ℕ}

def linearPart (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (T : B → B → ℝ) (b : B) :=
  fiber c (fun x => ρ x * ∑ i, (T (ports x i).1 (ports x i).2 - 1)) b / fiber c ρ b

def starPath (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (T : B → B → ℝ) (b : B) (z : ℝ) :=
  fiber c (fun x => ρ x * ∏ i, (1 + z*(T (ports x i).1 (ports x i).2 - 1))) b / fiber c ρ b

theorem star_derivative (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (T : B → B → ℝ) (b : B) :
    HasDerivAt (starPath c ports ρ T b) (linearPart c ports ρ T b) 0 := by
  let D := fun x i => T (ports x i).1 (ports x i).2 - 1
  have p (x : Ω) :
      HasDerivAt (fun z : ℝ => ∏ i, (1+z*D x i)) (∑ i, D x i) 0 := by
    have g (i : Fin d) : HasDerivAt (fun z : ℝ => 1+z*D x i) (D x i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D x i)).const_add 1)
    simpa using HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _ => g i)
  have f (x : Ω) : HasDerivAt (fun z : ℝ => if c x = b then
      ρ x * ∏ i, (1+z*D x i) else 0)
      (if c x = b then ρ x * ∑ i, D x i else 0) 0 := by
    by_cases e : c x = b
    · simpa [e] using (p x).const_mul (ρ x)
    · simpa [e] using hasDerivAt_const (0:ℝ) (0:ℝ)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => f x)).div_const (fiber c ρ b)

variable [Fintype B]

theorem first_cancellation (c : Ω → B) {ports : Ω → Fin d → B × B} {ρ : Ω → ℝ}
    {J T : B → B → ℝ} {μ : B → ℝ}
    (ref : ∀ a, 0 < fiber c ρ a)
    (law : PortLaw ρ ports (productTable J μ))
    (u : ∀ a, (∑ b, J a b * μ b) = 1)
    (v : ∀ a, (∑ b, J a b * μ b * T a b) = 1) :
    (∑ b, fiber c ρ b * linearPart c ports ρ T b) = 0 := by
  have total (w : Ω → ℝ) : (∑ b, fiber c w b) = ∑ x, w x := by
    simpa using (integrate_fiber c w (fun _ => 1)).symm
  have row (a) : (∑ b, productTable J μ a b * (T a b-1)) = 0 := by
    have e (b) : productTable J μ a b * (T a b-1) =
        μ a * (J a b * μ b * T a b - J a b * μ b) := by unfold productTable; ring
    simp_rw [e]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,v,u,sub_self,mul_zero]
  simp only [linearPart,mul_div_cancel₀ _ (ref _).ne']
  rw [total,law (fun a b => T a b - 1)]
  simp [row]

end Response.Regular
