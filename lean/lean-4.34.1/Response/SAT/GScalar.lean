module

public import Response.SAT.GAverage
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval)
abbrev Scalar := Measure UnitInterval
def powAt (n : ℕ) (u : UnitInterval) := u.val^n
def rad (n : ℕ) (u : UnitInterval) := √u.val * u.val^n

theorem scalar_ext {P Q : Scalar} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n, (∫ x, powAt n x ∂P) = ∫ x, powAt n x ∂Q) : P = Q := by
  have hi (R : Scalar) [IsFiniteMeasure R] (p : Polynomial ℝ) :
      Integrable (fun u : UnitInterval => p.eval u.val) R :=
    compact_int (p.continuous.comp continuous_subtypeVal)
  have he (p : Polynomial ℝ) : (∫ u, p.eval u.val ∂P) = ∫ u, p.eval u.val ∂Q := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [Polynomial.eval_add,integral_add (hi _ _) (hi _ _),hf,hg]
    | monomial n a =>
      simp only [Polynomial.eval_monomial,integral_const_mul]
      exact congrArg (fun x => a*x) (h n)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : C(UnitInterval,ℝ) := ⟨f,f.continuous⟩
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let D := P.real Set.univ + Q.real Set.univ + 1
  have hp := measureReal_nonneg (μ := P) (s := Set.univ)
  have hq := measureReal_nonneg (μ := Q) (s := Set.univ)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨p,hp'⟩ := exists_polynomial_near_continuousMap 0 1 g (ε/D) (by positivity)
  have aux (R : Scalar) [IsFiniteMeasure R] :
      |(∫ u, p.eval u.val ∂R) - ∫ u, f u ∂R| ≤ R.real Set.univ * (ε/D) := by
    have hf : Integrable (fun u => f u) R := compact_int f.continuous
    rw [← integral_sub (hi R p) hf]
    apply abs_integral_le_integral_abs.trans
    have hb (u : UnitInterval) : |p.eval u.val - f u| ≤ ε/D := by
      exact (Real.norm_eq_abs _).symm.le.trans
        (((p.toContinuousMapOn (Set.Icc 0 1) - g).norm_coe_le_norm u).trans hp'.le)
    simpa only [integral_const,smul_eq_mul,Pi.sub_apply] using!
      integral_mono ((hi R p).sub hf).abs (integrable_const _) hb
  have h₁ := aux P
  have h₂ := aux Q
  rw [he] at h₁
  have hm : D * (ε/D) = ε := by field_simp
  unfold D at hm
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hm,div_pos hε hd]

end Response.SAT.Frame