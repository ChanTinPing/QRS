module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOverflowSix
public import TrueFourCycleOpenWedgeModerateSix
public import TrueFourCycleOpenWedgeOneFakeSpread
public import TrueFourCycleActualSixModerate
@[expose] public section


/-! The actual six-sweep high-excess diagnostic on one named pivot,
as a function of the true accepted prefix and its original two
priority arrays. This directly applies the capped annealed estimate
without an abstract event-cover hypothesis. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.OffPathEnvelope JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

structure ActualOpenWedgeSixHost (Root : Type*) (g : Graph) (os : List Offer)
    (B D n sparsity : ℕ) (seed : Finset Edge) (seen : Finset ℕ) (d eta : ℝ) where
  init : ∀ T ∈ os, Eligible g T
  d₀ : ℕ
  label : Fin d₀ ≃ OfferType os
  pivot : Fin d₀
  a : Call Root g os B
  b : Call Root g os B
  c : Call Root g os B
  t₁ : ℝ
  t₂ : ℝ
  t₃ : ℝ
  aCovers : coversFocus seen (physicalCall a).focus
  bCovers : coversFocus seen (physicalCall b).focus
  cCovers : coversFocus seen (physicalCall c).focus
  aParent : (physicalCall a).parent = none
  bParent : (physicalCall b).parent = none
  cParent : (physicalCall c).parent = none
  aDepth : D+a.history.back.length ≤ B+1
  bDepth : D+b.history.back.length ≤ B+1
  cDepth : D+c.history.back.length ≤ B+1
  canonical : ∀ e ∈ g.toFinset, e.1 < e.2
  seedInside : seed ⊆ within seen g.toFinset
  enabled : ∀ T ∈ os, enabled seed T = true
  aSeed : (physicalCall a).focus ⊆ seed
  bSeed : (physicalCall b).focus ⊆ seed
  cSeed : (physicalCall c).focus ⊆ seed
  offers : Finset Offer
  offersComplete : ∀ T ∈ os, T ∈ offers
  bound : ∀ e ∈ g.toFinset, e.2 < n
  localPrice : BannedRealParentPairUpper g os B D d eta (2+2*((2*sparsity+15)*40))

def actualOpenWedgeSixOverflow {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n sparsity seed seen d eta)
    (x : OfferType os × Fin 2 → ℝ) : Prop :=
  Function.Injective x ∧
    (∀ pick : Offer → Fin 2, ¬ rawOfferWalkWithin A.offers (rawReplicaPriority os x pick) D) ∧
    40 ≤ (extraSnapshot (actualPresentation Root g os B A.init) seed seen
      (mixedTrace (actualPresentation Root g os B A.init) D
        (actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃))).card

def actualOpenWedgeSixModerate {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n sparsity seed seen d eta)
    (j : ℕ) (x : OfferType os×Fin 2→ℝ) : Prop :=
  let P := actualPresentation Root g os B A.init
  let jobs := actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃
  Function.Injective x ∧
  (∀ pick : Offer→Fin 2,¬rawOfferWalkWithin A.offers (rawReplicaPriority os x pick) D) ∧
  leftDiff A.pivot (braceScanRoot P A.label D A.a A.t₁) (braceTape A.label x)≠0 ∧
  (extraSnapshot P seed seen (mixedTrace P D jobs)).card=j

set_option maxHeartbeats 1700000 in
theorem actual_open_wedge_six_moderate_stamped_decode
    {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n sparsity seed seen d eta)
    (hSparse : ∀ U,(within U seed).card≤sparsity*U.card) (hInitial : seen.card≤2*seed.card)
    (j : ℕ) (hj : 0<j) (hjC : j≤40) (hd : 0<d) (he : 0≤eta)
    (x : OfferType os×Fin 2→ℝ) (hx : actualOpenWedgeSixModerate A j x) :
    let c := 2*sparsity+15
    let α := ((2*(c*j)*6:ℕ):ℝ)*((1+eta)^2*timeBudget d)
    ∃ (b₀ : Fin (2*(c*j)*(6*D)+1))
      (code : StampedMixedShape n seed.card b₀.val j c 6) (S : DecodedMixedStamp b₀.val),
      decodeMixedStamp seed seen code=some S ∧ S.pivot=(A.label A.pivot).val ∧
      (S.shape.decodedScaffold seed S.extras).card=seed.card+j+2*b₀.val ∧
      S.shape.decodedScaffold seed S.extras⊆g.toFinset ∧
      x∈stampedMixedEvent (g:=g) (os:=os) seed seen B D 0 (sixBracePickAtOffer A.label A.pivot) code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (stampedMixedEvent (g:=g) (os:=os) seed seen B D 0 (sixBracePickAtOffer A.label A.pivot) code)).toReal≤
          (1+2*d)^(4*(c*j))*α^b₀.val/(b₀.val.factorial:ℝ) := by
  intro c α
  obtain ⟨hI,hRaw,hDiff,hJ⟩ := hx
  let P := actualPresentation Root g os B A.init
  let hHost := fun T hT f hf => List.mem_toFinset.mpr
    ((eligible_iff_edges.mp (A.init T hT)) f (mem_faceEdges.mp hf))
  let Q := actual_brace_trace_chronological_causal P A.label A.pivot (braceTape A.label x)
    A.a A.b A.c A.t₁ A.t₂ A.t₃ seen D A.aCovers A.bCovers A.cCovers
  let L := Q.1.birthLog P hHost A.canonical A.seedInside
  have hE : L.extra.card=j := by
    have he := Q.1.extraSnapshot_eq P hHost A.canonical A.seedInside
    change (extraSnapshot P seed seen (mixedTrace P D
      (actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃))).card=j at hJ
    rw [←hJ]
    exact (congrArg Finset.card he).symm
  have hLab (i : Fin _) : L.label i<n := BirthLog.label_lt_of_host_ends L A.bound i
  have hActive :
      (scannerVisits (P.catalog ∘ P.next) (queryClock A.label (hybrid (braceTape A.label x) A.d₀) ∘ P.kind)
        D A.t₁ (P.catalog A.a)).2 ≠
      (scannerVisits (P.catalog ∘ P.next)
        (queryClock A.label (hybrid (pointSwap A.pivot (braceTape A.label x)) A.d₀) ∘ P.kind)
        D A.t₁ (P.catalog A.a)).2 := by
    intro h
    apply hDiff
    exact sub_eq_zero.mpr (congrArg pathBoolWeight h)
  have hW := actual_six_brace_active_real_parent_series_witness A.init A.label A.pivot x hI
    A.a A.b A.c A.t₁ A.t₂ A.t₃ D seen A.aCovers A.bCovers A.cCovers
    A.aParent A.bParent A.cParent A.aDepth A.bDepth A.cDepth A.canonical seed A.seedInside
    A.enabled A.aSeed A.bSeed A.cSeed A.offers A.offersComplete hRaw n sparsity 40 hSparse hInitial
    hd he A.localPrice hActive hLab (by rwa [hE]) (by rwa [hE])
  rw [hE] at hW
  exact hW

end
end JSP960.TrueFourCycle
