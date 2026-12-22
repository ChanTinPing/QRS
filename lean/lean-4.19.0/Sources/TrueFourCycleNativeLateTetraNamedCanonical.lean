module

public import TrueFourCycleNativeLateTetraNamedRoster
@[expose] public section

/-! Canonical capped query with a fixed tetrahedron, three specified
target edges in it, and one of its physical named faces as pivot.
All configuration hypotheses of the annealed bound are derived
here from the good complete accepted trajectory. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Filter
open scoped Topology BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeTetraDeclared (n : ℕ) (V : TetraNativeV n)
    (pivot : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Prop :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  traceGood (nativeC4Strong n) 0 g h ∧
    tetraNamedSeed V.val⊆G.toFinset ∧ pivot∈(suffixCatalog all G).toFinset

def nativeTetraDeclaredLoss (n : ℕ) (V : TetraNativeV n)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ)
    (pivot : Offer) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  if hh : nativeTetraDeclared n V pivot h then
    let all := physicalCompleteOffers n
    let G := host (physicalCompleteGraph n) h
    let os := suffixCatalog all G
    let k := nativeTerminalDepth n
    let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) k
      ⟨(roots i).val,hh.2.1 (roots i).property⟩
    let init := c4_suffix_catalog_eligible all G
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let Js := sixGroupedPhysicalStages phys ⟨pivot,hh.2.2⟩ r t
    let seed := tetraNamedSeed V.val
    let ban := tetraNamedBan seed os
    let P := actualPresentation Unit G os k init
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed V.val xs=∅)
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban k Js).stopAtMarkerGuard guard []
    let ν : Measure (ScopeKeys G os k ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (ν {x | ∃ z,(E.run x).2=.inr z}).toReal
  else 0

def nativeTetraDeclaredPrefixMass (n : ℕ) (V : TetraNativeV n)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ) (pivot : Offer) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h ∈ Q.outcomes, Q.weight h * nativeTetraDeclaredLoss n V roots t pivot h

set_option maxHeartbeats 8800000 in
theorem eventually_canonical_tetra_named_rejection :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Fin n→TetraNativeV n)
      (roots : ∀ i,Fin 3→{e // e∈tetraNamedSeed (V i).val})
      (t : Fin n→Fin 3→ℝ),
      (∑ i : Fin n,∑ p : ↑(tetraNativeNamedRoster n (V i)),
        nativeTetraDeclaredPrefixMass n (V i) (roots i) (t i) p.val) ≤
      (4:ℝ)*((n:ℝ)^(-9/4:ℝ)+2*(n:ℝ)^(-19:ℝ)) := by
  classical
  filter_upwards [eventually_native_tetra_effective_actual_roster,eventually_native_tetra_banned_local,
    eventually_canonical_native_C4_handoff] with n h hLocal hPhys
  intro V roots t
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let Good := nativeC4Strong n
  let cfg (i : Fin n) (p : ↑(tetraNativeNamedRoster n (V i))) : TetraNativeCfg n (V i) := fun w=>
    if hh : nativeTetraDeclared n (V i) p.val w then
      let hEnd : nativeC4Strong n H (host g w) := by
        simpa only [zero_add] using native_c4_trace_endpoint Good w hh.1
      let hG : NativeTerminalEndpoint n nativeC4CutA all (host g w) :=
        (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      some (nativeTetraNamedHost (V i) (host g w) hG hh.2.1 (roots i) (t i) ⟨p.val,hh.2.2⟩
        (hLocal _ hG))
    else none
  refine le_trans ?_ (h V cfg)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro p _
  unfold nativeTetraDeclaredPrefixMass tetraNamedEffectivePrefixMass
  apply Finset.sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw all H g).weight_nonneg w hw)
  unfold nativeTetraDeclaredLoss
  by_cases hh : nativeTetraDeclared n (V i) p.val w
  · have hh' : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w := hh.1
    simp only [dite_eq_left hh,ite_eq_left hh',cfg]
    exact le_rfl
  · simp only [dite_eq_right hh,cfg]
    split <;> exact le_rfl

end
end JSP960.TrueFourCycle
