module

public import TrueFourCycleNativeLateTetraNamedRosterDisabled
@[expose] public section

/-! Tetra named-marker exterior on the original accepted-prefix
law, with the seed face disabled in the actual suffix catalogue
and logical capacity twice the query depth. -/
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

def nativeTetraDisabledDeclared (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (pivot : Offer) (h : PrefixTrace (lowerCommonSteps n)) : Prop :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  traceGood (nativeC4Strong n) 0 g h ∧
    tetraNamedSeed V.val⊆G.toFinset ∧ pivot∈(seedDisabledCatalog all G T₀).toFinset

def nativeTetraDisabledDeclaredLoss (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ)
    (pivot : Offer) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  if hh : nativeTetraDisabledDeclared n T₀ V pivot h then
    let all := physicalCompleteOffers n
    let G := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog all G T₀
    let k := nativeTerminalDepth n
    let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) (2*k)
      ⟨(roots i).val,hh.2.1 (roots i).property⟩
    let init := seed_disabled_catalog_eligible all G T₀
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let Js := sixGroupedPhysicalStages phys ⟨pivot,hh.2.2⟩ r t
    let seed := tetraNamedSeed V.val
    let ban := tetraNamedBan seed os
    let P := actualPresentation Unit G os (2*k) init
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed V.val xs=∅)
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban k Js).stopAtMarkerGuard guard []
    let ν : Measure (ScopeKeys G os (2*k) ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (ν {x | ∃ z,(E.run x).2=.inr z}).toReal
  else 0

def nativeTetraDisabledDeclaredPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ) (pivot : Offer) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h ∈ Q.outcomes, Q.weight h * nativeTetraDisabledDeclaredLoss n T₀ V roots t pivot h

set_option maxHeartbeats 8800000 in
theorem eventually_canonical_tetra_disabled_named_rejection :
    ∀ᶠ n : ℕ in atTop, ∀ (T₀ : Offer) (V : Fin n→TetraNativeV n)
      (roots : ∀ i,Fin 3→{e // e∈tetraNamedSeed (V i).val})
      (t : Fin n→Fin 3→ℝ),
      (∑ i : Fin n,∑ p : ↑(tetraNativeNamedRoster n (V i)),
        nativeTetraDisabledDeclaredPrefixMass n T₀ (V i) (roots i) (t i) p.val) ≤
      (4:ℝ)*((n:ℝ)^(-9/4:ℝ)+2*(n:ℝ)^(-19:ℝ)) := by
  classical
  filter_upwards [eventually_native_tetra_effective_disabled_roster,eventually_native_tetra_disabled_banned_local,
    eventually_canonical_native_C4_handoff] with n h hLocal hPhys
  intro T₀ V roots t
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let Good := nativeC4Strong n
  let cfg (i : Fin n) (p : ↑(tetraNativeNamedRoster n (V i))) : TetraNativeDisabledCfg n T₀ (V i) := fun w=>
    if hh : nativeTetraDisabledDeclared n T₀ (V i) p.val w then
      let hEnd : nativeC4Strong n H (host g w) := by
        simpa only [zero_add] using native_c4_trace_endpoint Good w hh.1
      let hG : NativeTerminalEndpoint n nativeC4CutA all (host g w) :=
        (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      some (nativeTetraDisabledNamedHost (V i) (host g w) T₀ hG hh.2.1 (roots i) (t i) ⟨p.val,hh.2.2⟩
        (hLocal _ T₀ hG))
    else none
  refine le_trans ?_ (h T₀ V cfg)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro p _
  unfold nativeTetraDisabledDeclaredPrefixMass tetraNamedEffectiveDisabledPrefixMass
  apply Finset.sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw all H g).weight_nonneg w hw)
  unfold nativeTetraDisabledDeclaredLoss
  by_cases hh : nativeTetraDisabledDeclared n T₀ (V i) p.val w
  · have hh' : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w := hh.1
    simp only [dite_eq_left hh,ite_eq_left hh',cfg]
    exact le_rfl
  · simp only [dite_eq_right hh,cfg]
    split <;> exact le_rfl

end
end JSP960.TrueFourCycle
