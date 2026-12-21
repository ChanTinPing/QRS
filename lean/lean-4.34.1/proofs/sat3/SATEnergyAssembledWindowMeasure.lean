module

public import SATEnergyAssembledAtoms
@[expose] public section

/-!
# Gluing all independent child reports at one tested window

Selection asks only whether the two signed lists both hit. On coherent
child histories its answer is already available in each finite window.
The child product and conditioning therefore commute with the literal
report read, with no conditional independence asserted after selection.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def rawChildHistories (p : WholeHalf) : Measure (ChildHistoryFamily p) :=
  Measure.pi (fun c => halfFullKernel (indexedPhysicalHalf p c))

instance (p : WholeHalf) : IsProbabilityMeasure (rawChildHistories p) := by
  unfold rawChildHistories
  infer_instance

def rawChildCodes (p : WholeHalf) (d : ℕ) : Measure (ChildCodeFamily p) :=
  Measure.pi (fun c => exactEncodedLaw d (indexedPhysicalHalf p c))

instance (p : WholeHalf) (d : ℕ) : IsProbabilityMeasure (rawChildCodes p d) := by
  unfold rawChildCodes
  infer_instance

def keptChildCodes (p : WholeHalf) : Set (ChildCodeFamily p) := {S | rootCodesCompatible p S}

theorem keptChildCodes_measurable (p : WholeHalf) : MeasurableSet (keptChildCodes p) :=
  DiscreteMeasurableSpace.forall_measurableSet _

def keptChildHistories (p : WholeHalf) : Set (ChildHistoryFamily p) :=
  childCodesAt p 0 ⁻¹' keptChildCodes p

theorem keptChildHistories_measurable (p : WholeHalf) : MeasurableSet (keptChildHistories p) :=
  (keptChildCodes_measurable p).preimage (childCodesAt_measurable p 0)

theorem rawChildHistories_coherent (p : WholeHalf)
    (h : ∀ c,∀ᵐ r ∂halfFullKernel (indexedPhysicalHalf p c),completeCodeCoherent r) :
    ∀ᵐ r ∂rawChildHistories p,∀ c,completeCodeCoherent (r c) := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_eval (μ := fun i : PhysicalChildIndex p =>
    halfFullKernel (indexedPhysicalHalf p i)) c).quasiMeasurePreserving.ae (h c)

theorem childHistoryReports_map (p : WholeHalf) (d : ℕ)
    (h : ∀ c,halfKernelVerified (indexedPhysicalHalf p c)) :
    Measure.map (childCodesAt p d) (rawChildHistories p) = rawChildCodes p d := by
  unfold childCodesAt rawChildHistories rawChildCodes
  rw [Measure.pi_map_pi (fun _ => (finiteWarningRead_measurable d).aemeasurable)]
  congr 1
  funext c
  rw [← Kernel.map_apply _ (finiteWarningRead_measurable d),halfKernelVerified_is_exact (h c) d]

theorem childCodesAt_root (p : WholeHalf) (r : ChildHistoryFamily p)
    (hr : ∀ c,completeCodeCoherent (r c)) (c : PhysicalChildIndex p) (d : ℕ) :
    [] ∈ childCodesAt p 0 r c ↔ [] ∈ childCodesAt p d r c := by
  have he (e : ℕ) :
      warningRead (r c) [] = true ↔ [] ∈ childCodesAt p e r c :=
    warningRead_eq_window (fun k => (hr c k).2) [] (Nat.zero_le _)
  exact (he 0).symm.trans (he d)

theorem childCodesAt_safe (p : WholeHalf) (r : ChildHistoryFamily p)
    (hr : ∀ c,completeCodeCoherent (r c)) (s : Bool) (d : ℕ) :
    rootArmCodesSafe p s (childCodesAt p 0 r) ↔ rootArmCodesSafe p s (childCodesAt p d r) := by
  unfold rootArmCodesSafe
  simp only [childCodesAt_root p r hr _ d]

theorem keptChildHistories_map (p : WholeHalf) (d : ℕ)
    (h : ∀ c,halfKernelVerified (indexedPhysicalHalf p c))
    (hc : ∀ᵐ r ∂rawChildHistories p,∀ c,completeCodeCoherent (r c)) :
    Measure.map (childCodesAt p d) ((rawChildHistories p).restrict (keptChildHistories p)) =
      (rawChildCodes p d).restrict (keptChildCodes p) := by
  have hset : keptChildHistories p =ᵐ[rawChildHistories p] (childCodesAt p d ⁻¹' keptChildCodes p) := by
    filter_upwards [hc] with r hr
    change (rootArmCodesSafe p true (childCodesAt p 0 r) ∨ rootArmCodesSafe p false (childCodesAt p 0 r)) ↔
      (rootArmCodesSafe p true (childCodesAt p d r) ∨ rootArmCodesSafe p false (childCodesAt p d r))
    rw [childCodesAt_safe p r hr true d,childCodesAt_safe p r hr false d]
  rw [Measure.restrict_congr_set hset,← Measure.restrict_map
    (childCodesAt_measurable p d) (keptChildCodes_measurable p),childHistoryReports_map p d h]

def assembledWindow (p : WholeHalf) (S : ChildCodeFamily p) : TrueAddressCode :=
  joinedCodes p (assembledWarning p S) S

theorem assembledHalf_window_ae (p : WholeHalf) (d : ℕ)
    (hc : ∀ᵐ r ∂rawChildHistories p,∀ c,completeCodeCoherent (r c)) :
    (finiteWarningRead (d+1) ∘ assembledHalf p) =ᵐ[(rawChildHistories p).restrict (keptChildHistories p)]
      (assembledWindow p ∘ childCodesAt p d) := by
  filter_upwards [ae_restrict_of_ae hc (s := keptChildHistories p)] with r hr
  change joinedCodes p (assembledWarning p (childCodesAt p 0 r)) (childCodesAt p d r) =
    joinedCodes p (assembledWarning p (childCodesAt p d r)) (childCodesAt p d r)
  have he : assembledWarning p (childCodesAt p 0 r) =
      assembledWarning p (childCodesAt p d r) := by
    unfold assembledWarning
    simp only [childCodesAt_safe p r hr true d,childCodesAt_safe p r hr false d]
  rw [he]

theorem assembledHalf_window_map (p : WholeHalf) (d : ℕ)
    (h : ∀ c,halfKernelVerified (indexedPhysicalHalf p c))
    (hc : ∀ᵐ r ∂rawChildHistories p,∀ c,completeCodeCoherent (r c)) :
    Measure.map (finiteWarningRead (d+1))
      (Measure.map (assembledHalf p) ((rawChildHistories p).restrict (keptChildHistories p))) =
      Measure.map (assembledWindow p) ((rawChildCodes p d).restrict (keptChildCodes p)) := by
  rw [Measure.map_map (finiteWarningRead_measurable _) (assembledHalf_measurable p),
    Measure.map_congr (assembledHalf_window_ae p d hc),
    ← Measure.map_map (Measurable.of_discrete (f := assembledWindow p)) (childCodesAt_measurable p d),
    keptChildHistories_map p d h hc]

#print axioms childHistoryReports_map
#print axioms keptChildHistories_map
#print axioms assembledHalf_window_map
end Response.SATModel.EnergyBridge
