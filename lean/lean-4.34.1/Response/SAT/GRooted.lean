module

public import Response.SAT.GAverage
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection (batch stepLaw hit)
variable {ρ : Law} {d : ℝ} {M : ChannelLaw}

def tip (n : ℕ) (u : Input) := √u.2.val*u.1.val^n
def rooted (M : ChannelLaw) (n : ℕ) := ∫ u, tip n u ∂M.toMeasure
theorem tip_cont (n : ℕ) : Continuous (tip n) := by unfold tip; fun_prop

theorem rooted_step (M : ChannelLaw) (n j : ℕ) :
    rooted (stepLaw M j) n = (rooted M n)^j := by
  induction j with
  | zero => simp [rooted,stepLaw,tip,fullValue]
  | succ j ih =>
    have he : (stepLaw M (j+1)).toMeasure =
        (coupled (stepLaw M j) M).map (pairWith mult) := rfl
    unfold rooted
    rw [he,integral_map (pair_cont mult_cont).measurable.aemeasurable
      (tip_cont n).aestronglyMeasurable]
    have hx (p : Input × Input) :
        tip n (pairWith mult p) = tip n p.1 * tip n p.2 := by
      simp only [tip,pairWith,mult,sqrt_mul p.1.2.property.1,mul_pow]
      ring
    simp only [hx,coupled]
    rw [integral_prod_mul,← rooted,ih,pow_succ]
    rfl

theorem rooted_exp (hd : 0 ≤ d) (M : ChannelLaw) (n : ℕ) :
    rooted (batch d M) n = exp (d*(rooted M n-1)) := by
  have hh := poisson_sum d (stepLaw M) (compact_int (tip_cont n))
  simp only [max_eq_left hd] at hh
  apply hh.unique
  exact (ER.poisson_pgf d (rooted M n)).congr_fun fun j => by
    change ER.poissonMass d j * rooted (stepLaw M j) n = _
    rw [rooted_step]
end Response.SAT.Frame