module

public import SATEnergyFixedWindowStarMap
public import SATEnergyFixedWindowFull
@[expose] public section

/-! The real signed star charge uses the same Palm identity on positive
and negative parts. A single occurrence must not be counted twice. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def armsQty (f : Flag → ℝ) (v : RootVariableWorld) :=
  (∑ j : Fin (originalSignArm v.1 false).1,f (vFlag false j.val v)) +
    ∑ j : Fin (originalSignArm v.1 true).1,f (vFlag true j.val v)
def armsNat (F : Flag → ℝ≥0∞) (v : RootVariableWorld) :=
  armSum false (fun j w=>F (vFlag false j w)) v +
   armSum true (fun j w=>F (vFlag true j w)) v

theorem armsNat_m (F : Flag → ℝ≥0∞) (hF : Measurable F) : Measurable (armsNat F) :=
  (armSum_m false (fun i => hF.comp (vFlag_m false i))).add
    (armSum_m true (fun i => hF.comp (vFlag_m true i)))

theorem arms_split (f : Flag → ℝ) (v : RootVariableWorld) : armsQty f v =
    (armsNat (fun z=>ENNReal.ofReal (f z)) v).toReal -
      (armsNat (fun z=>ENNReal.ofReal (-f z)) v).toReal := by
  have hs (s : Bool) := weight_split (fun _ : Fin (originalSignArm v.1 s).1 => (1:ℝ))
    (fun j=>f (vFlag s j.val v)) (fun _=>zero_le_one)
  simp only [one_mul, ENNReal.ofReal_one] at hs
  unfold armsQty armsNat armSum
  rw [hs false,hs true,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)]
  ring

theorem armsQty_m {f : Flag → ℝ} (hf : Measurable f) : Measurable (armsQty f) := by
  rw [funext (arms_split f)]
  exact (armsNat_m _ hf.ennreal_ofReal).ennreal_toReal.sub
    (armsNat_m _ hf.neg.ennreal_ofReal).ennreal_toReal

def armRevenue (f : Flag → ℝ) (p : WholeStar) :=
  ∫ r,armsQty f (p,r) ∂rootedVariableMarkedKernel p

theorem revenue_m {f : Flag → ℝ} (hf : Measurable f) : Measurable (armRevenue f) :=
  ((armsQty_m hf).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=rootedVariableMarkedKernel)).measurable

theorem arms_price {f : Flag → ℝ} (hf : Measurable f) (hi : Integrable f edgeFlags) :
    Integrable (armRevenue f) wholeStarLaw ∧
    (∫ p,armRevenue f p ∂wholeStarLaw) = 3 * Boundary.density * ∫ z,f z ∂edgeFlags := by
  have hE (F : Flag → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z,F z ∂(intensity • edgeFlags)) = ∫⁻ v,armsNat F v ∂rootedVariableMarkedLaw := by
    rw [lintegral_smul_measure,smul_eq_mul]
    exact (full_palm F hF).1.symm
  obtain ⟨h,e⟩ := carry_real armsNat armsNat_m hE hf
    (hi.smul_measure (c:=intensity) ENNReal.ofReal_ne_top) _ (arms_split f)
  refine ⟨mean_fee (armsQty_m hf) (K:=rootedVariableMarkedKernel) h,?_⟩
  rw [integral_smul_measure,smul_eq_mul,intensity,ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num) Boundary.density_pos.le),rootedVariableMarkedLaw,
    Measure.integral_compProd h] at e
  exact e.symm

#print axioms arms_price
end Response.SATModel.ReverseReport.Cavity
end
