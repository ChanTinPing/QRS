module

public import SATReverseEdgeTrial
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

theorem paired_samples {X Y U V : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure X) (η : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (P : Kernel X U) (R : Kernel Y V) [IsMarkovKernel P] [IsMarkovKernel R] :
    MeasurePreserving (fun z : (X × Y) × U × V=>((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod η) ⊗ₘ (P ∥ₖ R)) ((μ ⊗ₘ P).prod (η ⊗ₘ R)) := by
  let f := fun z : (X × Y) × U × V=>((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hf : Measurable f := by unfold f;fun_prop
  refine ⟨hf, (Measure.prod_eq ?_).symm⟩
  intro S T hS hT
  rw [Measure.map_apply hf (hS.prod hT),Measure.compProd_apply ((hS.prod hT).preimage hf),
    Measure.compProd_apply hS,Measure.compProd_apply hT,
    ←MeasureTheory.lintegral_prod_mul
      (Kernel.measurable_kernel_prodMk_left (κ:=P) hS).aemeasurable
      (Kernel.measurable_kernel_prodMk_left (κ:=R) hT).aemeasurable]
  refine lintegral_congr fun z=>?_
  rw [Kernel.parallelComp_apply]
  exact Measure.prod_prod (μ:=P z.1) (ν:=R z.2) (s:=Prod.mk z.1 ⁻¹' S) (t:=Prod.mk z.2 ⁻¹' T)

variable {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
  {p : X→UnitInterval} {R : X→Bool→ProbabilityMeasure U}
  {M : Measure X} [IsProbabilityMeasure M]

def Lift.invPoint (L : Lift M p R ν) (z : X × U) : SAT.Input := neg2 (p z.1,L.post z.1 z.2)

theorem Lift.inv_preserving (L : Lift M p R ν) (hp : Measurable p) (hr : ReaderMeas R) :
    MeasurePreserving L.invPoint (M ⊗ₘ mixKernel hp hr) (invLaw ν).toMeasure := by
  have hu : Measurable (fun z : X × U => (p z.1, L.post z.1 z.2)) :=
    (hp.comp measurable_fst).prodMk L.measurable
  refine ⟨neg2_cont.measurable.comp hu,?_⟩
  change _ = ν.toMeasure.map neg2
  rw [L.mapped hp hr,Measure.map_map neg2_cont.measurable hu]
  rfl

abbrev VCWorld := (WholeHalf × Bool) × WholeClauseHalf
def lineKernel (K : Arms d) : Kernel VCWorld (Q d × Q d) :=
  (mixKernel Vprior_meas K.v_meas) ∥ₖ (mixKernel Cprior_meas K.c_meas)
instance lineMarkov (K : Arms d) : IsMarkovKernel (lineKernel K) := by unfold lineKernel;infer_instance

def ledger (A : VPost K ν) (B : CPost K κ) (z : VCWorld × Q d × Q d) :=
  (A.invPoint (z.1.1,z.2.1), B.invPoint (z.1.2,z.2.2))

theorem ledger_law (A : VPost K ν) (B : CPost K κ) :
    MeasurePreserving (ledger A B) ((Vground.prod Cground) ⊗ₘ lineKernel K)
      (SAT.coupled (invLaw ν) (invLaw κ)) := by
  have ha := A.inv_preserving Vprior_meas K.v_meas
  have hb := B.inv_preserving Cprior_meas K.c_meas
  have ht := paired_samples Vground Cground (mixKernel Vprior_meas K.v_meas) (mixKernel Cprior_meas K.c_meas)
  have hm : MeasurePreserving (Prod.map A.invPoint B.invPoint)
      ((Vground ⊗ₘ mixKernel Vprior_meas K.v_meas).prod (Cground ⊗ₘ mixKernel Cprior_meas K.c_meas))
      (SAT.coupled (invLaw ν) (invLaw κ)) := by
    refine ⟨ha.measurable.prodMap hb.measurable,?_⟩
    rw [←Measure.map_prod_map _ _ ha.measurable hb.measurable,ha.map_eq,hb.map_eq]
    rfl
  exact hm.comp ht

#print axioms ledger_law
end Response.SATModel.ReverseReport.Cavity
