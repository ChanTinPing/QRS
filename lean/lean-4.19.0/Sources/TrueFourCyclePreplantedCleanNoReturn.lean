module

public import TrueFourCyclePreplantedCleanKeys
public import TrueFourCycleNativeConeGateRoute
@[expose] public section

/-! Before the first additional geometric extra a caller cannot mix
one preplanted resource and one ordinary outside resource. An
invocation of a noncore face from a core caller enters a pair of
nonseed born spokes, and no later invocation in that branch returns
to the planted core. Eager reads of core types are therefore confined
to actual core callers, irrespective of their replica selectors. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2000000 in
theorem preplanted_clean_caller_core_or_outside
    {O C : Type*} {g : Graph} {os : List Offer} (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hClean : extraSnapshot P seed seen xs=∅) :
    let inside (c : C) := (P.data c).focus⊆seed
    let outside (c : C) := ∀ e∈(P.data c).focus,e∉seed
    (∀ c o,Action.read c o∈xs → inside c ∨ outside c) ∧
    (∀ c o,Action.invoke c o∈xs → inside c ∨ outside c) ∧
    (∀ c o,Action.invoke c o∈xs → outside c → outside (P.next o)) ∧
    (∀ c o,Action.invoke c o∈xs → ¬faceEdges (P.kind o)⊆seed → outside (P.next o)) ∧
    (∀ c o,Action.read c o∈xs → outside c → ¬faceEdges (P.kind o)⊆seed) := by
  classical
  intro inside outside
  have hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
  let L := h.birthLog P hHost hCanon hSeed
  have hEx : L.extra=∅ := (h.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hClean
  let core := L.asResourceForest.retain (L.repairMarks offers)
  have hMark : L.repairMarks offers=∅ := by
    apply Finset.card_eq_zero.mp
    have hS (U : Finset ℕ) : (within U L.seed).card≤L.seed.card*U.card := by
      by_cases he : U=∅
      · simp [he,within]
      · exact (Finset.card_filter_le _ _).trans
          (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)))
    have hBound := L.repairMarks_card offers L.seed.card hS
    rwa [hEx,Finset.card_empty,mul_zero,Nat.le_zero] at hBound
  have hCore : core=∅ := by simp [core,ResourceForest.retain,hMark]
  have hKinds := preplanted_enabled_or_inside P seed seen hHost hAll
  have hOr := preplanted_outside_orientation P hHost h hc hCanon hSeed hKinds hRoots offers hOffer
  have hEn := h.birthLog_enrolled P hHost hCanon hSeed
  have hBirth (c : C) (o : O) (ho : Action.invoke c o∈xs)
      (hEnabled : enabled seed (P.kind o)=true) :
      ∃ i, (P.data (P.next o)).focus={L.bornEdge i false,L.bornEdge i true} := by
    obtain ⟨hCat,hVerts⟩ := h.invoked_face_known P ho
    have hT := (P.sound c o hCat).1
    have hAd : L.asEnrollment.admitted (P.kind o) :=
      ⟨L.known_face_registered _ (hHost _ hT) (hEn.symm ▸ hVerts),hEnabled⟩
    have hRead : Action.read c o ∈ xs := by
      obtain ⟨pre,post,he⟩ := List.append_of_mem ho
      exact he.symm ▸ List.mem_append_left _ ((he ▸ hc).invoke_has_read)
    have hNat : NativeFocus P L offers c := by
      intro e he
      have hOrd : e∈L.ordinary := by
        have hu := actual_registered_focus_at_read P h hHost hCanon seed hSeed
          hRead he
        change e∈L.ordinary∪L.extra at hu
        simpa only [hEx,Finset.union_empty] using hu
      refine ⟨hOrd,by rw [hMark]; simp,fun hn=>?_⟩
      exact hOr.2 c o ho e he hOrd hn (by rw [show L.asResourceForest.retain (L.repairMarks offers)=∅ from hCore]; simp)
    obtain ⟨i,_,_,hi⟩ := native_unmarked_children P L offers hCat (hOffer _ hT) hAd hNat
    exact ⟨i,hi⟩
  have hOut (c : C) (o : O) (ho : Action.invoke c o∈xs)
      (hEnabled : enabled seed (P.kind o)=true) : outside (P.next o) := by
    obtain ⟨i,hi⟩ := hBirth c o ho hEnabled
    intro e he
    rw [hi] at he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact L.bornEdge_not_seed i false
    · obtain rfl := Finset.mem_singleton.mp he
      exact L.bornEdge_not_seed i true
  have hNext (c : C) (o : O) (ho : Action.invoke c o∈xs) :
      inside (P.next o) ∨ outside (P.next o) := by
    have hCat := (h.invoked_face_known P ho).1
    rcases hKinds _ (P.sound c o hCat).1 with hE|hT
    · exact Or.inr (hOut c o ho hE)
    · exact Or.inl (fun e he=> hT (Finset.mem_sdiff.mp (P.childFocus c o hCat ▸ he)).1)
  have hC := hc.good_callers (G:=fun c=>inside c ∨ outside c)
    (⟨fun c hc=>Or.inl (hRoots c hc),by simp⟩ : ReadyGood (fun c=>inside c ∨ outside c) (roots,∅))
    (fun c o ho _=>hNext c o ho)
  refine ⟨hC.1,hC.2,?_,?_,?_⟩
  · intro c o ho hO
    have hCat := (h.invoked_face_known P ho).1
    obtain ⟨e,he,hE⟩ := (P.sound c o hCat).2.2
    exact hOut c o ho ((hKinds _ (P.sound c o hCat).1).resolve_right
      (fun hT=>hO e he (hT (mem_faceEdges.mpr hE))))
  · intro c o ho hNo
    have hCat := (h.invoked_face_known P ho).1
    exact hOut c o ho ((hKinds _ (P.sound c o hCat).1).resolve_right hNo)
  · intro c o ho hO hT
    have hCat := (h.read_focus_known_at_end P ho).1
    obtain ⟨e,he,hE⟩ := (P.sound c o hCat).2.2
    exact hO e he (hT (mem_faceEdges.mpr hE))

end
end JSP960.TrueFourCycle

