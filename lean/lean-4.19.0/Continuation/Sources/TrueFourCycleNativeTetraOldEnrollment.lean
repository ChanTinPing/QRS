module

public import TrueFourCycleNativeCleanSixNamedReplay
public import TrueFourCycleNativeDistinctRootsNamedGate
public import TrueFourCycleNativeExteriorNamedSupport
public import TrueFourCycleNativePrefixTetraDrift
@[expose] public section

/-! One clean nonzero tetra owner invokes a true face distinct from
the physically disabled seed. That invocation enrolls the omitted
fourth label in the original, unaugmented six-scan ledger. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B q m dOrd : ℕ}

set_option maxHeartbeats 20000000 in
theorem actual_clean_nonzero_tetra_owner_enrolls_old
    (T₀ : Offer) (hDisabled : T₀∉os) (z : ℕ)
    (hinit : ∀ U∈os,Eligible g U) (ban : Finset Offer)
    (hCan : ∀ e∈g.toFinset,e.1<e.2)
    (hInd : within (insert z (faceVerts T₀)) g.toFinset=tetraNamedSeed (insert z (faceVerts T₀)))
    (hBan : ∀ U∈os,U∈ban↔faceEdges U⊆tetraNamedSeed (insert z (faceVerts T₀)))
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (a : Fin 3→HostEdge g) (tag : Fin 3→Root)
    (hA : Function.Injective a) (hR : ∀ i,r i=rootCall (tag i) {a i})
    (hOrigin : ∀ i,(a i).val∈faceEdges T₀) (hB : 0<B) (hq : q≤B)
    (phys : OfferType os≃Fin m) (ordinal : EffectiveScopedBase g os B ban≃Fin dOrd)
    (T : OfferType os) (x : ScopeKeys g os B ban Bool→ℝ)
    (u : EffectiveScopedBase g os B ban) :
    let P := actualPresentation Root g os B hinit
    let orig := faceVerts T₀
    let seen := insert z orig
    let seed := tetraNamedSeed seen
    let Js := sixGroupedPhysicalStages phys T r t
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    extraSnapshot P seed seen (U.run x).1=∅ →
    (∃ c a,Action.read c a∈(U.run x).1 ∧ logicalMarkerOf (Root:=Root) seed ban a=u) →
    rawMarkerOf ban u=T →
    declaredEffectiveCoreBrace ban phys ordinal q r t u x≠0 →
    seen⊆advance P orig (U.run x).1 := by
  classical
  intro P orig seen seed Js U hClean hRead hRaw hNon
  let J := Js.map (fromScopedStage seed ban x)
  have hLog : (U.run x).1=mixedTrace P q J := by
    change (U.run x).1=mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban x))
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js x,
      ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
      mapOutcome_run]
  have hOrig (i : Fin 3) : coversFocus orig (P.data (r i)).focus := by
    change coversFocus orig (physicalCall (r i)).focus
    rw [hR]
    intro e he
    have hv : e=(a i).val := by simpa [physicalCall,physicalFocus,rootCall] using he
    exact hv.symm ▸ face_edge_endpoints (hOrigin i)
  have hFoc (i : Fin 3) : (physicalCall (r i)).focus⊆seed := by
    rw [hR]
    intro e he
    have hv : e=(a i).val := by simpa [physicalCall,physicalFocus,rootCall] using he
    subst e
    have hS : faceVerts T₀⊆seen := Finset.subset_insert _ _
    exact (triangle_edges_subset_tetra_iff_vertices T₀ seen).mpr hS (hOrigin i)
  have hInit (i : Fin 3) : (r i).history.back=[] ∧ (r i).parent=none := by rw [hR]; exact ⟨rfl,rfl⟩
  have hSup (i : Fin 3) : supportedFocus (r i) := by
    rw [hR]
    change ({a i}:Finset (HostEdge g)).card≤1
    simp
  have hJRoot (Z : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hZ : Z∈J) :
      ∃ i : Fin 3,Z.root=r i := by
    obtain ⟨j,hj,hEq⟩ := List.mem_map.mp hZ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨sixSelectorRoot i,congrArg MixedJob.root hEq.symm⟩
  have hCh := mixedTrace_chronology P q J orig (fun y hy=>by
    obtain ⟨i,hi⟩ := hJRoot y hy
    rw [hi]
    exact hOrig i)
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let num := groupedClockOrdinal raw phys ordinal
  have hNon' : activePassiveBrace (num u)
      (routedBraceScore ban num q (r 0) (t 0))
      (routedBraceScore ban num q (r 1) (t 1))
      (routedBraceScore ban num q (r 2) (t 2))
      (ordinalMasterTape num x)≠0 := hNon
  have hReplay := clean_six_actual_owner_replays_all_named_invocations hinit seed seen ban
    hCan hInd hBan phys ordinal u q hB hq r t hFoc hInit hSup x
  rw [hLog] at hClean hRead ⊢
  have hJ : Js=sixGroupedPhysicalStages phys (raw u) r t := by
    change sixGroupedPhysicalStages phys T r t=_
    have hMarker : raw u=T := hRaw
    rw [hMarker]
  have hTrace : mixedTrace P q J=
      mixedTrace (actualPresentation Root g os B hinit) q
        ((sixGroupedPhysicalStages phys (rawMarkerOf ban u) r t).map (fromScopedStage seed ban x)) := by
    change mixedTrace P q (Js.map (fromScopedStage seed ban x))=
      mixedTrace P q ((sixGroupedPhysicalStages phys (raw u) r t).map (fromScopedStage seed ban x))
    rw [hJ]
  have hReplay' : ∀ (j : Fin 6) (U : OfferType os),
      let s := (sixSelectorMode j).pick num (num.symm (num u))
      U∈projectedInvokes (routedNamedInvokeKey ban)
        (timed (masterScoreSelector x s∘realRoutedEffectiveKey (Root:=Root) ban)
          (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) q
          (.inl (r (sixSelectorRoot j))) (t (sixSelectorRoot j))).1 →
      ∃ c a,Action.invoke c a∈mixedTrace P q J ∧ a.2=U := by
    intro j U s hU
    have hC := hClean
    have hRead' := hRead
    rw [hTrace] at hC hRead'
    have hApply := hReplay hC hRead' j U
    specialize hApply (by simpa only [s,Equiv.symm_apply_apply] using hU)
    rw [←hTrace] at hApply
    exact hApply
  obtain ⟨c,o,hInv,hNamed⟩ := nonzero_distinct_root_brace_invokes_a_named_offer_in_original
    hinit ban x num (num u) q r t a tag hA hR (mixedTrace P q J) hReplay' hNon'
  have hExists : o.2.val∈os := List.mem_toFinset.mp o.2.property
  have hFace := (triangle_edges_subset_tetra_iff_vertices o.2.val seen).mp
    ((hBan _ hExists).mp hNamed)
  have hz : z∈faceVerts o.2.val := by
    by_cases hn : z∈faceVerts o.2.val
    · exact hn
    · exfalso
      have hs : faceVerts o.2.val⊆faceVerts T₀ := by
        intro v hv
        rcases Finset.mem_insert.mp (hFace hv) with he|hh
        · exact (hn (he ▸ hv)).elim
        · exact hh
      have hCard : (faceVerts T₀).card≤(faceVerts o.2.val).card := by
        simp only [faceVerts_card,le_refl]
      have he := offer_eq_of_verts_eq (Finset.eq_of_subset_of_card_le hs hCard)
      exact hDisabled (he ▸ hExists)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact (hCh.invoked_face_known P hInv).2 hz
  · exact (advance_extends P orig _) hv

end
end JSP960.TrueFourCycle
