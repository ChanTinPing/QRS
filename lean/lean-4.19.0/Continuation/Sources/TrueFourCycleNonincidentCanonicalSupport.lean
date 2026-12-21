module

public import TrueFourCycleNonincidentHostFreeSupport
public import TrueFourCycleNonincidentCanonicalFiber
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem nonincident_linked_actions_host_free_support
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ) (xs : List (Action C O))
    (h : Chronology P seen xs) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (base : Offer) (y : ℕ)
    (hy : y∈seen) (hBase : faceVerts base⊆seen) (hAway : y∉faceVerts base)
    (hLinks : forwardOrdinaryLinks base ((timelineVisits P xs).map PivotVisit.face))
    (hBan : ∀ T∈(timelineVisits P xs).map PivotVisit.face,¬faceVerts T⊆seen)
    (hReach : ∃ T∈(timelineVisits P xs).map PivotVisit.face,y∈faceVerts T) :
    seed.card+2*(firstIntroductions seen (timelineVisits P xs)).length+1≤
      (nonincidentVisitFaceSupport seed (timelineVisits P xs)).card := by
  let V := timelineVisits P xs
  let W := V.map PivotVisit.face
  have hPool (T : Offer) (hT : T∈W) : T∈os := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hT
    obtain ⟨c,o,hin,hvEq⟩ := (timeline_visit_mem_invoked P xs v).mp hv
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem hin
    have hc := ((hSplit ▸ h : Chronology P seen (a++Action.invoke c o::b)).at_invoke P).1
    rw [←hvEq,(visit_spec P hc).1]
    exact (P.sound c o hc).1
  obtain ⟨pre,T,post,prev,x,hW,hPrev,hClean,_hyT,hx,hxPrev,hCross⟩ :=
    first_nonincident_touch_has_cross_edge seen y hy base W hAway hLinks hBan
      (fun U hu e he=>hCanon e (hHost U (hPool U hu) he)) hReach
  obtain ⟨a,b,hV,ha,hb⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨ps,qs,hXs,hPs,_hQs⟩ := timeline_visits_split_at_registered_prefix P xs a b hV
  have hPrevM : prev∈pre := by
    rcases List.mem_cons.mp hPrev with rfl|hp
    · exact False.elim (hx (hBase hxPrev))
    · exact hp
  rw [←ha] at hPrevM
  obtain ⟨u,hU,rfl⟩ := List.mem_map.mp hPrevM
  have hUP : u∈timelineVisits P ps := hPs.symm ▸ hU
  obtain ⟨c,o,hMem,hEq⟩ := (timeline_visit_mem_invoked P ps u).mp hUP
  have hH : Chronology P seen (ps++qs) := hXs ▸ h
  have hc : o∈P.catalog c := by
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem hMem
    have hh : Chronology P seen (a++Action.invoke c o::b) := hSplit ▸ hH.prefix P
    exact (hh.at_invoke P).1
  have hPrevX : x∈faceVerts (P.kind o) := by
    rw [←(visit_spec P hc).1,hEq]
    exact hxPrev
  have hBefore (c : C) (o : O) (ho : Action.invoke c o∈ps) : y∉faceVerts (P.kind o) := by
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem ho
    have hh : Chronology P seen (a++Action.invoke c o::b) := hSplit ▸ hH.prefix P
    have hv : visit P c o∈timelineVisits P ps :=
      (timeline_visit_mem_invoked P ps _).mpr ⟨c,o,ho,rfl⟩
    rw [hPs] at hv
    have hf : (visit P c o).face∈pre := by rw [←ha]; exact List.mem_map_of_mem hv
    simpa only [(visit_spec P (hh.at_invoke P).1).1] using hClean _ hf
  have hT : T∈W := by rw [hW]; exact List.mem_append_right _ List.mem_cons_self
  have hIn : edge x y∈nonincidentVisitFaceSupport seed (timelineVisits P xs) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T,List.mem_toFinset.mpr hT,hCross⟩)
  rw [hXs] at hIn ⊢
  exact nonincident_literal_birth_face_support P hHost hH hCanon hSeed x y hy hx
    (physical_invoked_face_covered P (hH.prefix P) hMem hPrevX) hBefore (hHost T (hPool T hT) hCross) hIn


/-- Outer spread sees this one literal, host-independent numeric edge set. -/
def nonincidentCanonicalSupport {n ℓ b d : ℕ} (seed : Finset Edge)
    (start : Offer) (seen : List ℕ) (c : NonincidentPaidCode n ℓ b d) : Finset Edge :=
  seed ∪ ((nonincidentCanonicalWord start seen (unpackNonincidentDigits c.1)).getD []).toFinset.biUnion faceEdges

theorem nonincident_canonical_support_of_real_word {n ℓ b d : ℕ}
    (seed : Finset Edge) (start : Offer) (seen : List ℕ) (c : NonincidentPaidCode n ℓ b d)
    (V : List PivotVisit)
    (hD : NonincidentDecodes start seen (unpackNonincidentDigits c.1) (V.map PivotVisit.face)) :
    nonincidentCanonicalSupport seed start seen c=nonincidentVisitFaceSupport seed V := by
  unfold nonincidentCanonicalSupport nonincidentVisitFaceSupport
  rw [nonincident_canonical_word_eq _ _ hD]
  rfl

theorem nonincident_word_face_support_card_upper (seed : Finset Edge) (word : List Offer) :
    (seed ∪ word.toFinset.biUnion faceEdges).card≤seed.card+3*word.length := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have hB : (word.toFinset.biUnion faceEdges).card≤word.toFinset.card*3 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun T _=>le_of_eq (faceEdges_card T))
  exact hB.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (List.toFinset_card_le _))

end
end JSP960.TrueFourCycle
