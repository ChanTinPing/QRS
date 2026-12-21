module

public import SATReverseStarValid
public import Mathlib.MeasureTheory.Integral.Pi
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

open MeasurableSpace
variable {X U : Type} [MeasurableSpace X] [MeasurableSpace U]

def independentWord (n : ℕ) (P : Kernel X U) [IsMarkovKernel P] :
    Kernel (Fin n → X) (Fin n → U) where
  toFun x := Measure.pi (fun k => P (x k))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    refine MeasurableSpace.induction_on_inter
      (generateFrom_pi (α:=fun _ : Fin n => U)).symm isPiSystem_pi ?_ ?_ ?_ ?_ s hs
    · simp
    · intro s hs
      obtain ⟨t,ht,rfl⟩ := hs
      rw [Set.mem_univ_pi] at ht
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_prod _ fun k _ => (P.measurable_coe (ht k)).comp (measurable_pi_apply k)
    · intro s hs ih
      simp_rw [prob_compl_eq_one_sub hs]
      exact measurable_const.sub ih
    · intro f hd hf ih
      simp_rw [measure_iUnion hd hf]
      exact Measurable.tsum ih

instance independentWord_markov (n : ℕ) (P : Kernel X U) [IsMarkovKernel P] :
    IsMarkovKernel (independentWord n P) :=
  ⟨fun x => by change IsProbabilityMeasure (Measure.pi (fun k => P (x k)));infer_instance⟩

theorem word_samples (n : ℕ) (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Kernel X U) [IsMarkovKernel P] :
    MeasurePreserving (fun z : (Fin n→X) × (Fin n→U)=>fun i=>(z.1 i,z.2 i))
      ((Measure.pi (fun _=>μ)) ⊗ₘ independentWord n P)
      (Measure.pi (fun _=>μ ⊗ₘ P)) := by
  let g := fun z : (Fin n→X) × (Fin n→U)=>fun i=>(z.1 i,z.2 i)
  have hg : Measurable g := by unfold g;fun_prop
  refine ⟨hg,(Measure.pi_eq ?_).symm⟩
  intro s hs
  rw [Measure.map_apply hg (MeasurableSet.univ_pi hs)]
  have hx := (MeasurableSet.univ_pi hs).preimage hg
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _=>measure_ne_top _ _)).mp
  rw [Measure.compProd_apply hx,←integral_toReal
    (Kernel.measurable_kernel_prodMk_left (κ:=independentWord n P) hx).aemeasurable
    (ae_of_all _ fun _=>measure_lt_top _ _),ENNReal.toReal_prod]
  let f := fun i x => (P x (Prod.mk x ⁻¹' s i)).toReal
  refine Eq.trans ?_ ((integral_fin_nat_prod_eq_prod (μ:=fun _=>μ) f).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z=>?_ )
    change ((Measure.pi (fun k => P (z k))) (Set.univ.pi (fun k=>Prod.mk (z k) ⁻¹' s k))).toReal = _
    rw [Measure.pi_pi,ENNReal.toReal_prod]
  · refine Finset.prod_congr rfl fun i _=>?_
    rw [Measure.compProd_apply (hs i)]
    exact integral_toReal (Kernel.measurable_kernel_prodMk_left (κ:=P) (hs i)).aemeasurable
      (ae_of_all _ fun _=>measure_lt_top _ _)

#print axioms word_samples
end Response.SATModel.ReverseReport.Cavity
