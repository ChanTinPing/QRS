module

public import SATEnergyActualVariablePort
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
@[expose] public section

/-! Actual variable-centered star with coherent BP marks before a
socket is selected. Both physical arm words preserve their original
Poisson counts, even though each socket payload reads the surrounding
real mark configuration with that socket deleted. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory
namespace Response.SATModel.EnergyBridge

def rootedVariableMarkedKernel : Kernel WholeStar MarkedPath :=
  halfFullKernel.comap gatherStar gatherStar_measurable

instance : IsMarkovKernel rootedVariableMarkedKernel := by
  unfold rootedVariableMarkedKernel
  infer_instance

def rootedVariableMarkedLaw : Measure RootVariableWorld :=
  wholeStarLaw ⊗ₘ rootedVariableMarkedKernel

theorem rootedVariableMarkedLaw_bare :
    Measure.map Prod.fst rootedVariableMarkedLaw=wholeStarLaw :=
  Measure.fst_compProd wholeStarLaw rootedVariableMarkedKernel

def actualVariableArmWord (d : ℕ) (s : Bool) (w : RootVariableWorld) :
    CountedReport (LiteralEdgeReport d) :=
  ⟨(originalSignArm w.1 s).1,fun i => (variablePortSymbol d s i.val w).2⟩

theorem actualVariableArmWord_measurable (d : ℕ) (s : Bool) :
    Measurable (actualVariableArmWord d s) := by
  let F : RootVariableWorld×ℕ→CountedReport (LiteralEdgeReport d) :=
    fun p => ⟨p.2,fun i => (variablePortSymbol d s i.val p.1).2⟩
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    exact (measurable_sigma_mk_of n).comp
      (Measurable.of_eval (fun i : Fin n => measurable_snd.comp (variablePortSymbol_measurable d s i.val)))
  have hK : Measurable (fun w : RootVariableWorld => (originalSignArm w.1 s).1) :=
    countedDegreeNat_measurable.comp ((originalSignArm_measurable s).comp measurable_fst)
  exact hF.comp (measurable_id.prodMk hK)

theorem actualVariableArmWord_degree (d : ℕ) (s : Bool) (w : RootVariableWorld) :
    (actualVariableArmWord d s w).1=(originalSignArm w.1 s).1 := rfl

#print axioms rootedVariableMarkedLaw_bare
#print axioms actualVariableArmWord_measurable
end Response.SATModel.EnergyBridge
