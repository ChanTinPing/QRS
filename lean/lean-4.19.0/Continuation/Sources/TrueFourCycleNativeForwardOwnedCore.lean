module

public import TrueFourCycleNativeActualOwnedIndexedFrame
public import TrueFourCycleNativeOpenUnorderedBraceCover
public import TrueFourCycleNativeOwnedCoreCatalogue
public import TrueFourCycleNativeOwnedCoreRoster
public import TrueFourCycleNativeRawToRoutedWitness
@[expose] public section

/-! The actual nonzero capped raw six-score always has a core in the
finite owner roster. The old ledger stays in its original order;
scope preplanting does not replace or resample any physical clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def literalNativeRawSixMark
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) : ℝ :=
  signedSixReadout (List.ofFn fun j : Fin 6=>
    let Y := trueRawSixJob phys pivot r t x j
    (timed Y.get catalog nextCall q Y.root Y.cutoff).2)

theorem literal_raw_six_mark_is_scoped
    (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    literalNativeRawSixMark phys pivot q r t x =
      signedSixReadout ((scopedCatalogueAnswerHistory catalog seed ban q
        (sixGroupedPhysicalStages phys pivot r t)).run (x∘scopedReplayClockPhysical ban)).2 := by
  rw [scoped_six_actual_answer_list]
  unfold literalNativeRawSixMark
  congr 1
  apply congrArg List.ofFn
  funext j
  have hGet : (fun o : Address Root g os B=>x (o.2,(sixSelectorMode j).pick phys pivot o.2)) =
      (fun o : Address Root g os B=>x (rawMarkerOf ban (logicalMarkerOf seed ban o),
        (sixSelectorMode j).pick phys pivot o.2)) := by
    funext o
    rw [rawMarkerOf_logicalMarkerOf]
  exact congrArg (fun f=>(timed f catalog nextCall q (r (sixSelectorRoot j))
    (t (sixSelectorRoot j))).2) hGet

theorem literal_raw_six_ledger_is_scoped
    (hinit : ∀ U∈os,Eligible g U)
    (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    mixedTrace (actualPresentation Root g os B hinit) q (List.ofFn (trueRawSixJob phys pivot r t x)) =
      mixedTrace (actualPresentation Root g os B hinit) q ((sixGroupedPhysicalStages phys pivot r t).map
        (fromScopedStage seed ban (x∘scopedReplayClockPhysical ban))) := by
  rw [trueRawSixJobs_eq_scoped_physical_pullback]

set_option maxHeartbeats 22000000 in
theorem actual_capped_nonzero_raw_six_has_finite_owner
    (hinit : ∀ U∈os,Eligible g U) (T : Offer)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (a : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {a j})
    (hA : Function.Injective a) (hOrigin : ∀ j,(a j).val∈faceEdges T)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (hComplete : ∀ U : Offer,faceEdges U⊆g.toFinset→U≠T→U∈os) :
    let P := actualPresentation Root g os B hinit
    let full := mixedTrace P q (List.ofFn (trueRawSixJob phys pivot r t x))
    literalNativeRawSixMark phys pivot q r t x≠0 →
    (extraSnapshot P (faceEdges T) (faceVerts T) full).card≤1 →
    ∃ F∈nativeOwnedCoreRoster n q,F.owns T (a 0).val P full := by
  classical
  intro P full hNon hFew
  let rootTag (j : Fin 3) : SeedTag (faceEdges T) := ⟨(a j).val,hOrigin j⟩
  have hTag : Function.Injective rootTag := fun i j h=>hA (Subtype.ext (congrArg (fun z : SeedTag (faceEdges T)=>z.val) h))
  have hFocus (j : Fin 3) : (physicalCall (r j)).focus={(a j).val} := by
    rw [hR]
    simp [rootCall,physicalCall,physicalFocus]
  have hInit (j : Fin 3) : (r j).history.back=[] ∧ (r j).parent=none := by
    rw [hR]
    exact ⟨rfl,rfl⟩
  have hSup (j : Fin 3) : supportedFocus (r j) := by
    rw [hR]
    change ({a j}:Finset (HostEdge g)).card≤1
    simp
  have hFrame := genuine_nonzero_six_selects_owned_clean_indexed_physical_core
    hinit T ∅ phys pivot q r t x hHost hCanon hSeed hEnabled rootTag hTag hFocus hComplete
  dsimp only at hFrame
  rw [←literal_raw_six_ledger_is_scoped hinit (faceEdges T) ∅ phys pivot q r t x,
    ←literal_raw_six_mark_is_scoped (faceEdges T) ∅ phys pivot q r t x] at hFrame
  rcases hFrame hNon hFew with ⟨v,L,xs,hL,hV,hT,hAll,hKnown,_,hClear⟩|⟨z,hV,hAll,_,hKnown,_,hClear⟩
  · let seen := conePathVertices v xs
    let seed := conePathCore v xs
    let ban := os.toFinset.filter (fun U=>faceEdges U⊆seed)
    have hBan (U : Offer) (hU : U∈os) : U∈ban↔faceEdges U⊆seed := by simp [ban,hU]
    obtain ⟨τ,hτ,hNames⟩ := actual_open_core_named_roster_from_disabled_completeness os T v xs
      hL hV hT hAll hEnabled hComplete ban hBan
    have hRootIn (j : Fin 3) : (a j).val∈conePathSeed v xs := hT ▸ hOrigin j
    have hAllFocus (j : Fin 3) : (physicalCall (r j)).focus⊆seed := by
      rw [hFocus]
      exact Finset.singleton_subset_iff.mpr (conePathSeed_subset_core v xs (hRootIn j))
    let ord : EffectiveScopedBase g os B ban≃Fin (Fintype.card (EffectiveScopedBase g os B ban)) :=
      Fintype.equivFin _
    have hW := nonzero_owned_clean_physical_mark_has_routed_witness hinit seed seen ban
      hCanon hAll hBan phys ord pivot q hB hQ r t hAllFocus hInit hSup x
    dsimp only at hW
    rw [←literal_raw_six_ledger_is_scoped hinit seed ban phys pivot q r t x,
      ←literal_raw_six_mark_is_scoped seed ban phys pivot q r t x] at hW
    obtain ⟨u,_,hu⟩ := hW hClear hNon
    obtain ⟨hFirst,hLen⟩ := nonzero_clean_open_brace_original_order_covers_length
      hinit ban v xs hV hL τ hτ hNames (x∘scopedReplayClockPhysical ban)
      (groupedClockOrdinal (rawMarkerOf ban) phys ord)
      (groupedClockOrdinal (rawMarkerOf ban) phys ord u) q r t a tag hR hA hRootIn hu
    have hVerts := cone_seed_recovers_face_vertices v xs hL hV T hT
    obtain ⟨hVB,hXB⟩ := actual_induced_cone_vertices_bounded v xs hBound hAll
    rcases hFirst with hF|hF
    · refine ⟨.cone v L xs,native_owned_roster_mem_cone xs hLen hVB hXB,?_⟩
      exact ⟨⟨hL,hV,hVerts,hT,hAll,hF,named_abstract_faces_from_indexed_cone v xs hV⟩,
        hKnown,by rwa [OwnedMarkedCore.support,hAll]⟩
    · let ys := reverseConeLabels xs
      have hVy : ∀ i,v≠ys i := fun i=>hV i.rev
      have hXy : ∀ i,ys i<n := fun i=>hXB i.rev
      have hVerty : faceVerts T={v,ys 0,ys (Fin.last L)} := by
        rw [hVerts]; ext w; simp [ys,or_comm]
      have hY : within (conePathVertices v ys) g.toFinset=conePathCore v ys := by simpa [ys] using hAll
      refine ⟨.cone v L ys,native_owned_roster_mem_cone ys hLen hVB hXy,
        ⟨hL,hVy,hVerty,by simpa [ys] using hT,hY,by simpa [ys,coneSpoke] using hF,
          named_abstract_faces_from_indexed_cone v ys hVy⟩,?_,?_⟩
      · simpa [P,full,ys,OwnedMarkedCore.support] using hKnown
      · simpa [P,full,ys,OwnedMarkedCore.support,hAll] using hClear
  · have hz : z∉faceVerts T := by
      intro he
      rw [Finset.insert_eq_of_mem he,faceVerts_card] at hV
      omega
    exact ⟨.tetra z,native_owned_roster_mem_tetra (actual_induced_tetra_vertex_bounded T hz hBound hAll),
      ⟨hz,hAll⟩,hKnown,by rwa [OwnedMarkedCore.support,hAll]⟩

end
end JSP960.TrueFourCycle
