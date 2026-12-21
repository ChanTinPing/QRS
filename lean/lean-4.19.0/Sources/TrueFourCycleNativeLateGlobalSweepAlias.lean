module

public import TrueFourCycleNativeLateStageDiscrepancy
@[expose] public section

/-! The actual six-stage brace comparison uses one global old
history. Cleanliness lives in that history; it is not assumed
again for each stage when it is replayed from an empty ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 4100000 in
theorem a_selector_disagreement_inside_clean_global_sweep_is_a_real_old_owner_read
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (s : OrdinalPivotSelector) (x : ScopeKeys g os B ban Bool→ℝ)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ)
    (a : Call Root g os B) (t : ℝ)
    (hFocus : (physicalCall a).focus⊆seed) (hStart : a.history.back=[])
    (hCap : q≤B) (hSup : supportedFocus a)
    (whole : CatalogTape Root g os B) (roots : Set (Call Root g os B))
    (hChron : Chronology (actualPresentation Root g os B hinit) seen whole)
    (hCa : Causal nextCall (roots,∅) whole)
    (hRoot : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen whole=∅) :
    let scope := logicalMarkerOf (Root:=Root) seed ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let p : Address Root g os B→ℝ := fun o=>x (scope o,s.pick phys (raw pivot) o.2)
    let E : EffectiveScopedBase g os B ban→ℝ :=
      fun u=>x (u,s.pick (groupedClockOrdinal raw phys localOrd) pivot u)
    let old := (timed p catalog nextCall q a t).1
    old⊆whole →
    ((timed p catalog nextCall q a t).2 ≠
      (timed (E∘realRoutedEffectiveKey ban) (realRoutedEffectiveCatalogue ban)
        (realRoutedEffectiveNext ban) q (.inl a) t).2) →
    ∃ c o,Action.read c o∈old ∧ o.2=raw pivot ∧ scope o≠pivot := by
  classical
  intro scope raw p E old hSub hDiff
  have hCat (c : Call Root g os B) (o : Address Root g os B) (ho : Action.invoke c o∈old) :
      catalog (nextCall o)=logicalEffectiveCatalog ban (nextCall o) :=
    (actual_clean_invocation_installs_equal_effective_catalog hinit hChron hCa hCanon hAll hRoot
      ban hBan hClean (hSub ho)).symm
  have hSame := timed_congr_on_actual_entered_catalogues catalog (logicalEffectiveCatalog ban)
    nextCall p q a t (logical_effective_catalog_initial_eq ban a hStart).symm hCat
  have hRouted := routed_effective_bits_equal_original_on_induced_core hinit seed seen ban hAll hBan
    E q a t hSup hFocus (by rw [hStart]; rfl) (by simpa [hStart] using hCap)
  have hRaw (o : Address Root g os B) : raw (scope o)=o.2 := rawMarkerOf_logicalMarkerOf seed ban o
  have hPhys : (fun o=>x (scope o,s.pick phys (raw pivot) (raw (scope o))))=p := by
    funext o
    change x (scope o,s.pick phys (raw pivot) (raw (scope o)))=
      x (scope o,s.pick phys (raw pivot) o.2)
    rw [hRaw]
  have hDiff' : (timed p (logicalEffectiveCatalog ban) nextCall q a t).2 ≠
      (timed (E∘scope) (logicalEffectiveCatalog ban) nextCall q a t).2 := by
    intro hh
    exact hDiff ((congrArg Prod.snd hSame).trans (hh.trans hRouted))
  obtain ⟨o,ho,hAlias,hDifferent⟩ := physical_selector_scanner_flip_has_genuine_other_owner_read
    raw phys localOrd s scope (logicalEffectiveCatalog ban) nextCall x pivot q a t (hPhys.symm ▸ hDiff')
  rw [hPhys,←hSame] at ho
  obtain ⟨c,hCo⟩ := mem_reads_iff.mp ho
  exact ⟨c,o,hCo,(hRaw o).symm.trans hAlias,hDifferent⟩

end
end JSP960.TrueFourCycle
