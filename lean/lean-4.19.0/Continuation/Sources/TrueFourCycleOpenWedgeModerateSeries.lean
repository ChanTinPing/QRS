module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeModeratePricing
public import TrueFourCycleActualStampBridge
@[expose] public section

/-! A genuine positive-extra marked tape directly meets the fixed
stopped-prefix decoder's witness format. The cutoff is the structural
birth bound, not a second uncontrolled clock cutoff. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2600000 in
theorem actual_mixed_pivotal_real_parent_series_witness
    {Root : Type*} {g : Graph} {os : List Offer} {B W : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (fallback : Fin Js.length)
    (roots : Set (Call Root g os B)) (hRootSet : ∀ J ∈ Js, J.root ∈ roots)
    (hSeen : ∀ J ∈ Js, coversFocus seen (physicalCall J.root).focus)
    (hRoot : ∀ J ∈ Js, (physicalCall J.root).parent = none)
    (prio : MixedJob (Address Root g os B) (Call Root g os B) ℝ → Offer → ℝ)
    (hPrio : ∀ J ∈ Js, J.get = fun o => prio J o.2.val)
    (hInject : ∀ J ∈ Js, Function.Injective (fun o : OfferType os => prio J o.val))
    (hDepth : ∀ J ∈ Js, k + J.root.history.back.length ≤ B+1)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset) (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (physicalCall c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    (hCap : ∀ J ∈ Js, ¬ rawOfferWalkWithin offers (prio J) k)
    (x : OfferType os × Fin W → ℝ) (replica : Offer → Fin Js.length → Offer → Fin W)
    (left right : Address Root g os B → ℝ) (root : Call Root g os B) (t : ℝ)
    (hLeft : MixedJob.mk left root t ∈ Js) (hRight : MixedJob.mk right root t ∈ Js)
    (target : Offer)
    (hRaw : ∀ J : Fin Js.length, prio (Js.get J) = rawReplicaPriority os x (replica target J))
    (path : List (Address Root g os B))
    (hPath : PairedPivotPath (catalog ∘ nextCall) (fun o => o.2.val) target k left right t (catalog root) path)
    (n a jCap : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card)
    {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedRealParentPairUpper g os B k d eta (2+2*((2*a+15)*jCap))) :
    let P := actualPresentation Root g os B hinit
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := mixedTrace_chronology P k Js seen hSeen
    let L := H.birthLog P hHost hCanon hSeed
    let j := L.extra.card
    let c := 2*a+15
    let α := ((2*(c*j)*Js.length : ℕ) : ℝ)*((1+eta)^2*timeBudget d)
    (∀ i, L.label i < n) → 0 < j → j ≤ jCap →
    ∃ (b : Fin (2*(c*j)*(Js.length*k)+1))
      (code : StampedMixedShape n seed.card b.val j c Js.length) (S : DecodedMixedStamp b.val),
      decodeMixedStamp seed seen code = some S ∧ S.pivot = target ∧
      (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*b.val ∧
      S.shape.decodedScaffold seed S.extras ⊆ g.toFinset ∧
      x ∈ stampedMixedEvent (g := g) (os := os) seed seen B k fallback replica code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (stampedMixedEvent (g := g) (os := os) seed seen B k fallback replica code)).toReal ≤
        (1+2*d)^(4*(c*j))*α^b.val/(b.val.factorial : ℝ) := by
  intro P hHost H L j c α hLabel hj hjCap
  obtain ⟨stamp,G,hSize,hCode,hPivot,hCard,hSupport,hb,hCert,hMass⟩ :=
    actual_mixed_pivotal_real_parent_priced_packet hinit k seen Js fallback roots hRootSet hSeen hRoot
      prio hPrio hInject hDepth hCanon seed hSeed hEnabled hRoots offers hOffer hCap x
      (replica target) hRaw left right root t hLeft hRight target path hPath
      n a jCap hSparse hInitial hd hEta hLocal hLabel hj hjCap
  exact actual_priced_packet_is_annealed_witness seed seen fallback replica stamp G L.extra
    (pivotMarks L offers target) target hSize (Nat.lt_succ_of_le hb) hCode hPivot hCard hSupport x hCert hMass

end
end JSP960.TrueFourCycle
