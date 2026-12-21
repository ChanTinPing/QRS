module

public import TrueFourCycleNativeLateNamedPivotAnnealed
public import TrueFourCycleCanonicalSeedSixRaw
@[expose] public section

/-! A named effective six-rejection at a fixed preplant is charged
by the literal true six-sweep cap plus the raw-depth gate exception.
The change of tape is exact for the rejection event, and is not
applied to selected positive marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set AnnotatedProgram
open scoped List ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def tetraNamedEffectiveStop {Root : Type*} {g : Graph} {os : List Offer}
    {B D n : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (S : TetraNamedPivotHost Root g os B D n seed seen d eta)
    (ban : Finset Offer) :
    Set (ScopeKeys g os B ban Bool→ℝ) :=
  let P := actualPresentation Root g os B S.init
  let phys : OfferType os ≃ Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  let Js := sixGroupedPhysicalStages phys S.pivot S.r S.t
  let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
  let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban D Js).stopAtMarkerGuard guard []
  {x | ∃ z,(E.run x).2=.inr z}

set_option maxHeartbeats 4500000 in
theorem tetra_named_effective_stop_le_raw_cap_and_depth
    {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer}
    {B D n : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (S : TetraNamedPivotHost Root g os B D n seed seen d eta)
    (ban : Finset Offer) (hB : 0<B) (hD : D≤B)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed) :
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (μ (tetraNamedEffectiveStop S ban)).toReal ≤ (ν {x | tetraNamedRawLoss S x}).toReal +
      (ν {x | ¬seedSixRaw os D x}).toReal := by
  classical
  intro μ ν
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let P := actualPresentation Root g os B S.init
  let phys : OfferType os ≃ Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
  let Js := sixGroupedPhysicalStages phys S.pivot S.r S.t
  let key (r : RealKeys os Bool→ℝ) := nativeFin2Tape r
  let νB : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let A : Set (RealKeys os Bool→ℝ) := {r | 1≤(extraSnapshot P seed seen
    (mixedTrace P D (Js.map (fun J=>purePhysicalStageJob J r)))).card}
  have hF (J) (hJ : J∈Js) : ∃ i : Fin 3,J.root=S.r i := by
    change J∈List.ofFn _ at hJ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨sixSelectorRoot i,rfl⟩
  have hRoot (J) (hJ : J∈Js) : (physicalCall J.root).focus⊆seed := by
    obtain ⟨i,hi⟩ := hF J hJ
    exact hi.symm ▸ S.focus i
  have hStart (J) (hJ : J∈Js) : J.root.history.back=[] ∧ J.root.parent=none := by
    obtain ⟨i,hi⟩ := hF J hJ
    exact hi.symm ▸ S.start i
  have hCap (J) (hJ : J∈Js) : D+J.root.history.back.length≤B := by
    rw [(hStart J hJ).1,List.length_nil,Nat.add_zero]
    exact hD
  have hEq := preplanted_late_rejection_physical_effective_probability_eq S.init seed seen ban D Js
    hB hRoot hStart hCap S.canonical S.induced hBan
  have hRaw (r) : (1≤(extraSnapshot P seed seen
    (mixedTrace P D (Js.map (fun J=>purePhysicalStageJob J r)))).card)↔r∈A := Iff.rfl
  have hMass : μ (tetraNamedEffectiveStop S ban)=νB A := by
    refine hEq.trans ?_
    congr 1
    ext r
    exact (preplanted_raw_rejection_iff_physical_full_trace_extra S.init seed seen ban D Js
      hRoot S.canonical S.induced r).trans (hRaw r)
  let good : Set (OfferType os×Fin 2→ℝ) := {x | tetraNamedRawLoss S x}
  let bad : Set (OfferType os×Fin 2→ℝ) := {x | ¬seedSixRaw os D x}
  have hCover : A⊆nativeFin2Tape ⁻¹' (good∪bad) := by
    intro r hr
    by_cases h : seedSixRaw os D (key r)
    · left
      have hy : (fun i : RealKeys os Bool=>key r (i.1,if i.2 then 1 else 0))=r := by
        funext i
        obtain ⟨u,b⟩ := i
        cases b <;> rfl
      exact ⟨h.1,h.2,by rw [hy]; exact hRaw r |>.mpr hr⟩
    · exact Or.inr h
  rw [hMass]
  have h₀ := measure_mono (μ:=νB) hCover
  rw [nativeFin2Tape_measure_preimage os (good∪bad)] at h₀
  have h₁ := h₀.trans (measure_union_le (μ:=ν) good bad)
  have hTop := ENNReal.add_ne_top.mpr ⟨measure_ne_top ν good,measure_ne_top ν bad⟩
  exact (ENNReal.toReal_mono hTop h₁).trans_eq
    (ENNReal.toReal_add (measure_ne_top ν good) (measure_ne_top ν bad))

end
end JSP960.TrueFourCycle
