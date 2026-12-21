module

public import TrueFourCycleActualTwoActiveEnrollment
public import TrueFourCycleActualSixOverflowAnnealed
@[expose] public section

/-! The genuine moderate two-extra sector carries a stamped physical
pivot. In contrast to the large-overflow discard, summing this sector
has no free factor equal to the number of possible pivot triangles. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def actualSixModerate {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta)
    (j : ℕ) (x : OfferType os×Fin 2→ℝ) : Prop :=
  let P := actualPresentation Root g os B A.init
  let jobs := actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃
  Function.Injective x ∧
  (∀ pick : Offer→Fin 2,¬rawOfferWalkWithin A.offers (rawReplicaPriority os x pick) D) ∧
  leftDiff A.pivot (braceScanRoot P A.label D A.a A.t₁) (braceTape A.label x)≠0 ∧
  (extraSnapshot P seed seen (mixedTrace P D jobs)).card=j

theorem BirthLog.label_lt_of_host_ends {b n : ℕ} (L : BirthLog b)
    (h : ∀ e∈L.host,e.2<n) (i : Fin b) : L.label i<n := by
  have h0 : edge (L.label i) (L.parent i false) ∈ L.host :=
    (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i false))).1
  have h1 := h _ h0
  change max (L.label i) (L.parent i false)<n at h1
  exact (le_max_left _ _).trans_lt h1

set_option maxHeartbeats 1700000 in
theorem actual_six_moderate_stamped_decode
    {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta)
    (hSparse : ∀ U,(within U seed).card≤sparsity*U.card) (hInitial : seen.card≤2*seed.card)
    (j : ℕ) (hj : 0<j) (hjC : j≤40) (hd : 0<d) (he : 0≤eta)
    (x : OfferType os×Fin 2→ℝ) (hx : actualSixModerate A j x) :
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
  have hW := actual_six_brace_active_series_witness A.init A.label A.pivot x hI
    A.a A.b A.c A.t₁ A.t₂ A.t₃ D seen A.aCovers A.bCovers A.cCovers
    A.aParent A.bParent A.cParent A.aDepth A.bDepth A.cDepth A.canonical seed A.seedInside
    A.enabled A.aSeed A.bSeed A.cSeed A.offers A.offersComplete hRaw n sparsity 40 hSparse hInitial
    hd he A.localPrice hActive hLab (by rwa [hE]) (by rwa [hE])
  rw [hE] at hW
  exact hW

end
end JSP960.TrueFourCycle

