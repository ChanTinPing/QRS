module

public import SATReverseIndependentWord
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

theorem copies_preserving {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    {μ : Measure X} {η : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {f : X → U} (h : MeasurePreserving f μ η) (n : ℕ) :
    MeasurePreserving (fun x : Fin n→X=>f ∘ x) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => η) := by
  refine ⟨measurable_pi_iff.mpr fun i => h.measurable.comp (measurable_pi_apply i),
    (Measure.pi_eq ?_).symm⟩
  intro s hs
  have hg : Measurable (fun x : Fin n→X => f ∘ x) :=
    measurable_pi_iff.mpr fun i => h.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
  change (Measure.pi (fun _ : Fin n=>μ)) (Set.univ.pi (fun i=>f ⁻¹' s i)) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => h.measure_preimage (hs i).nullMeasurableSet

theorem triple_dist (ν : SAT.ChannelLaw) :
    MeasurePreserving (fun x : Fin 3→SAT.Input => (x 0,x 1,x 2))
      (Measure.pi (fun _ => ν.toMeasure)) (SAT.product ν ν ν) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν.toMeasure) 0
  have g := measurePreserving_piFinTwo (fun _ : Fin 2 => ν.toMeasure)
  exact ((MeasurePreserving.id ν.toMeasure).prod g).comp h

def cKernel (K : Arms d) := independentWord 3 (mixKernel Vprior_meas K.v_meas)
instance cMarkov (K : Arms d) : IsMarkovKernel (cKernel K) := by unfold cKernel;infer_instance

def cBook (A : VPost K ν) (z : cWorld × (Fin 3 → Q d)) : SAT.Triple :=
  let e := fun i => (Vprior (z.1 i),A.post (z.1 i) (z.2 i))
  (e 0,e 1,e 2)

theorem cBook_law (A : VPost K ν) :
    MeasurePreserving (cBook A) ((Measure.pi (fun _=>Vground)) ⊗ₘ cKernel K)
      (SAT.product ν ν ν) := by
  have ha : MeasurePreserving (fun z : (WholeHalf × Bool) × Q d=>(Vprior z.1,A.post z.1 z.2))
      (Vground ⊗ₘ mixKernel Vprior_meas K.v_meas) ν.toMeasure :=
    ⟨(Vprior_meas.comp measurable_fst).prodMk A.measurable,(A.mapped Vprior_meas K.v_meas).symm⟩
  exact (triple_dist ν).comp ((copies_preserving ha 3).comp
    (word_samples 3 Vground (mixKernel Vprior_meas K.v_meas)))

def clauseCharge (p : SAT.Triple) := SAT.raw (SAT.posterior p) (SAT.prior p)
theorem clauseCharge_meas : Measurable clauseCharge := by
  unfold clauseCharge SAT.raw SAT.posterior SAT.prior Observation.logCost
  fun_prop

theorem cBook_int (A : VPost K ν) :
    Integrable (clauseCharge ∘ cBook A) ((Measure.pi (fun _=>Vground)) ⊗ₘ cKernel K) := by
  have hi := (A.cal Vprior_meas K.v_meas Vprior_law).interior Boundary.regular
  exact (cBook_law A).integrable_comp_of_integrable (SAT.edge_integrable hi hi ν).1

def cTrialPrice (A : VPost K ν) (x : cWorld) :=
  ∫ u, clauseCharge (cBook A (x,u)) ∂cKernel K x

theorem cTrialPrice_meas (A : VPost K ν) : Measurable (cTrialPrice A) :=
  ((clauseCharge_meas.comp (cBook_law A).measurable).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=cKernel K)).measurable

theorem cTrialPrice_int (A : VPost K ν) :
    Integrable (cTrialPrice A) (Measure.pi (fun _=>Vground)) := by
  have hi := cBook_int A
  have ha := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  exact ha.2.mono' (cTrialPrice_meas A).aestronglyMeasurable
    (.of_forall fun _=>norm_integral_le_integral_norm _)

theorem cTrialPrice_eq (A : VPost K ν) :
    (∫ x,cTrialPrice A x ∂Measure.pi (fun _=>Vground)) = SAT.edge ν ν ν := by
  change _ = ∫ p,clauseCharge p ∂SAT.product ν ν ν
  rw [←(cBook_law A).map_eq,integral_map (cBook_law A).measurable.aemeasurable
    clauseCharge_meas.aestronglyMeasurable]
  exact (Measure.integral_compProd (cBook_int A)).symm

theorem cTrialPrice_actual (A : VPost K ν) (x : cWorld) (hx : cGood A x) :
    cTrialPrice A x = (cTrial A x hx).price id cMask := by
  simp only [Trial.price,c_partition]
  rfl

#print axioms cTrialPrice_eq
#print axioms cTrialPrice_actual
end Response.SATModel.ReverseReport.Cavity
