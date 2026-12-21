module

public import TrueFourCycleNonincidentNativePhysicalScan
public import TrueFourCycleNonincidentCoupledMarginals
public import TrueFourCycleNonincidentAmbientRawPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival.ChronologicalScan MeasureTheory Set
open scoped BigOperators Classical
open JSP960.BookPrivateCavity
noncomputable section

/-- Actual masked greedy scan event for a fixed physical accepted prefix
and a native all-copy tape with the designated OFF clock pinned. -/
def NativeNonincidentCase.physicalDiff
    {I : Type*} {off : I} {z : Offer} {g : Graph}
    {seed : Finset Edge} {y n : ℕ} (K : NativeNonincidentCase I off z g seed y n)
    (s : ℝ) (x : ClockWithout off→ℝ) : Prop :=
  let r := K.localTape x
  let A := openedOrder (K.os.filter fun u=>decide (u≠z))
    (nativeForwardPriority K.label K.pivot r false) s
  let B := openedOrder K.os (nativeForwardPriority K.label K.pivot r true) s
  (K.e.val∈(scan g A).1 ∧ K.e.val∉(scan g B).1) ∨
  (K.e.val∈(scan g B).1 ∧ K.e.val∉(scan g A).1)

theorem actual_nonincident_physical_prefix_eq_canonical
    {H I : Type*} [Fintype I] (Q : OutcomeLaw H) (off : I)
    (z : Offer) (seed : Finset Edge) (y n : ℕ) (host : H→Graph) (good : H→Prop)
    (cfg : ∀ h,Option (NativeNonincidentCase I off z (host h) seed y n))
    (s : ℝ) (hs : s≤1) :
    let ν : Measure (ClockWithout off→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    mixedClockMass Q (fun _=>ν)
      (fun h=>{x | good h ∧ ∃ K,cfg h=some K ∧ K.physicalDiff s x}) =
    mixedClockMass Q (fun _=>ν)
      (fun h=>{x | good h ∧ ∃ K,cfg h=some K ∧
        nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}) := by
  classical
  intro ν
  unfold mixedClockMass
  apply Finset.sum_congr rfl
  intro h _
  congr 2
  apply measure_congr
  cases hK : cfg h with
  | none => exact Filter.Eventually.of_forall (fun x=>by simp [hK])
  | some K =>
    filter_upwards [native_nonincident_ambient_physical_scan_ae K s hs] with x hx
    apply propext
    change (good h ∧ ∃ J,cfg h=some J ∧ J.physicalDiff s x) ↔
      (good h ∧ ∃ J,cfg h=some J ∧ nativeCutoffDiscrepant J.label J.pivot (J.localTape x) s J.e)
    simp [hK]
    exact fun _=>
      (show nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e ↔
        K.physicalDiff s x from hx).symm

end
end JSP960.TrueFourCycle
