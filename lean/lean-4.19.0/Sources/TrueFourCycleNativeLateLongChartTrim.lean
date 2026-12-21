module

public import TrueFourCycleNativeLateActualTetraBudget
public import TrueFourCycleNativeLateLongChartPrice
public import TrueFourCycleNativeOpenCoreIncidences
@[expose] public section

/-! True enlarged stopped diagram for a long path: the entire
old programme remains priceable with 44 deletions per incident
row, independent of the named length. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 5700000 in
theorem literal_old_long_core_chart_has_uniform_trim
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hNamed : ∀ T∈os,faceEdges T⊆seed→∃ j,(τ j).val=T)
    (M : Finset Edge) (hM : M.card≤20) (assayBan : Finset Offer) (core : Finset Edge)
    (hBan : ∀ T∈os,T∈assayBan↔faceEdges T⊆core)
    (old : CatalogTape Root g os B)
    (H : Chronology (actualPresentation Root g os B hinit) seen old) :
    let P := actualPresentation Root g os B hinit
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let hh (T : Offer) (ht : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T ht)) f (mem_faceEdges.mp hf))
    let log := H.birthLog P hh hCanon hs
    log.extra=∅ → core=preplantRetainedPairs log (log.retainedBirths M) →
    ∀ e,(incidence (os.toFinset\(trimOffers os assayBan).toFinset) e).card≤44 := by
  intro P hs hh log hEx hCore e
  have hQ (T : Offer) (hT : T∈os) : T∈assayBan↔
      faceEdges T⊆preplantRetainedPairs log (log.retainedBirths M) := by
    rw [hBan T hT,←hCore]
  have hh := enlarged_clean_old_trim_incidence_uses_actual_core_rows log M hEx hAll
    (actualBirthType hinit seen old) (canonical_actual_birth_verts hinit hh H hCanon hs)
    os assayBan hQ e
  have hTwo := open_cone_named_rows_card_le_two v vs hv (fun j=>(τ j).val) hτ
    seed os.toFinset (fun T hT=>hNamed T (List.mem_toFinset.mp hT)) e
  change (incidence (os.toFinset\(trimOffers os assayBan).toFinset) e).card≤
    (incidence (namedOldCoreTypes seed os.toFinset) e).card+2+2*M.card at hh
  omega

end
end JSP960.TrueFourCycle

