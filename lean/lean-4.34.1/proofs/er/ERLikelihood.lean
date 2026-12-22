module

public import ERPriceAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! Conditional report densities for each true port tag. They are
normalized separately even at labels of very small prior mass. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}


local instance : IsProbabilityMeasure Γ.val := Γ.property

structure Reader (Γ : Channel A) where
  read : A → C(Posterior A,ℝ)
  nonneg : ∀ a q, 0 ≤ read a q
  scale : ∀ a, (∫ q, read a q ∂Γ.val) = 1

def Reader.original {p : Probe.Law A} (cal : Calibrated Γ p)
    (pos : ∀ a, 0 < p.w a) : Reader Γ where
  read a := ⟨fun q => q.val a / p.w a,
    ((continuous_apply a).comp continuous_subtypeVal).div_const _⟩
  nonneg a q := div_nonneg (q.property.1 _) (pos a).le
  scale a := by
    change (∫ q, q.val a / p.w a ∂Γ.val) = 1
    rw [integral_div]
    exact (congrArg (fun x => x / p.w a) (cal a)).trans (div_self (pos a).ne')

abbrev Draw (Γ : Channel A) (h : ℕ) :=
  Measure.pi (fun _ : Fin h => Γ.val)

variable (K : Reader Γ) (w : Fin h → A)

def Reader.likelihood (q : Fin h → Posterior A) := ∏ j, K.read (w j) (q j)

theorem Reader.continuous : Continuous (K.likelihood w) :=
  continuous_finsetProd _ fun j _ => (K.read (w j)).continuous.comp (continuous_apply j)

theorem Reader.mass : (∫ q, K.likelihood w q ∂Draw Γ h) = 1 := by
  unfold Reader.likelihood Draw
  rw [integral_fintype_prod_eq_prod (fun j q => K.read (w j) q) (μ:=fun _ => Γ.val)]
  exact Finset.prod_eq_one fun _ _ => K.scale _

def Reader.info (a : A) := ∫ q, cash (K.read a q) ∂Γ.val

theorem Reader.cash_split :
    (∫ q, cash (K.likelihood w q) ∂Draw Γ h) = ∑ j, K.info (w j) := by
  unfold Reader.likelihood
  simp_rw [cash_factor]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_fintype_prod_eq_prod (fun j q =>
      if j=i then cash (K.read (w j) q) else K.read (w j) q) (μ:=fun _ => Γ.val)]
    rw [prod_eq_single i]
    · simp [Reader.info]
    · intro j _ hj
      simp only [ite_eq_right hj,K.scale]
    · simp
  intro i _
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  apply continuous_finsetProd
  intro j _
  by_cases hj : j = i
  · simp only [ite_eq_left hj]
    exact Real.continuous_mul_log.comp ((K.read (w j)).continuous.comp (continuous_apply j))
  simp only [ite_eq_right hj]
  exact (K.read (w j)).continuous.comp (continuous_apply j)

#print axioms Reader.cash_split
end Response.ERLower.Information
