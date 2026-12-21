module

public import TrueFourCycleIndependentOffShortActualPairFootprint
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

def OffNativeTrunkStep.raw {G : Graph} {T : Finset Offer} (x : OffNativeTrunkStep G T) :
    Offer×Edge := (x.face.val,x.finish.val)

theorem off_native_actual_forward_decorate
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (W : DegreeGateWord) :
    ∀ (e : CutEdge G) p, degreeGateAllowedWord T e.val p W →
    ∃ D : List (OffNativeTrunkStep G T), ∃ f : CutEdge G,
      offNativeTrunkChain hw e D f ∧
      D.map OffNativeTrunkStep.raw=W ∧ f.val=degreeGateWordEnd e.val W := by
  induction W with
  | nil =>
    intro e p _
    exact ⟨[],e,rfl,rfl,rfl⟩
  | cons st W ih =>
    rcases st with ⟨τ,u⟩
    intro e p h
    obtain ⟨hT,_,he,hu,hne,hTail⟩ := h
    let t : CutFace T := ⟨τ,hT⟩
    let f : CutEdge G := ⟨u,List.mem_toFinset.mpr (eligible_iff_edges.mp (hw τ hT) u hu)⟩
    let a : OffNativeTrunkStep G T := ⟨e,t,f⟩
    obtain ⟨L,g,hl,hW,hEnd⟩ := ih f (some τ) hTail
    refine ⟨a::L,g,⟨rfl,?_,?_,?_,hl⟩,?_,?_⟩
    · exact (mem_physicalFace G T hw t e).mpr (mem_faceEdges.mpr he)
    · exact (mem_physicalFace G T hw t f).mpr (mem_faceEdges.mpr hu)
    · exact fun h=>hne (congrArg Subtype.val h).symm
    · simpa only [List.map_cons,a,OffNativeTrunkStep.raw,t,f] using
        congrArg (List.cons (τ,u)) hW
    · rw [hEnd]
      cases W with
      | nil => rfl
      | cons w W =>
        simp only [degreeGateWordEnd, List.getLast?_cons_cons]
        cases hLast : (w :: W).getLast? with
        | none => exact False.elim (List.cons_ne_nil _ _ (List.getLast?_eq_none_iff.mp hLast))
        | some last => rfl

def OffNativeTrunkStep.move {G : Graph} {T : Finset Offer} (x : OffNativeTrunkStep G T) :
    OffFreshBackwardMove G T := ⟨x.face,x.finish⟩

theorem off_native_decorated_moves_legal {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (D : List (OffNativeTrunkStep G T)) :
    ∀ (s : OffFreshBackwardState G) (f : CutEdge G),
      offNativeTrunkChain hw s.1 D f→
        offFreshActualBackwardLegal hw s (D.map OffNativeTrunkStep.move) := by
  induction D with
  | nil => intro s f _; trivial
  | cons a D ih =>
    intro s f h
    have hs : a.start=s.1 := h.1
    exact ⟨hs ▸ h.2.1,h.2.2.1,fun hn=>h.2.2.2.1 (hs.trans hn.symm),
      ih _ f h.2.2.2.2⟩

theorem off_native_decorated_faces_read {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) :
    offBackwardFacesUnion (D.map OffNativeTrunkStep.move) =
      offRawFaceVerts (D.map OffNativeTrunkStep.raw) := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    change faceVerts x.face.val∪offBackwardFacesUnion (D.map OffNativeTrunkStep.move)=
      faceVerts x.face.val∪offRawFaceVerts (D.map OffNativeTrunkStep.raw)
    rw [ih]

theorem off_native_decorated_faces_reverse {G : Graph} {T : Finset Offer}
    (D : List (OffNativeTrunkStep G T)) :
    offRawFaceVerts ((D.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw) =
      offRawFaceVerts (D.map OffNativeTrunkStep.raw) := by
  induction D with
  | nil => rfl
  | cons x D ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      off_raw_faceVerts_append,ih]
    simp [offRawFaceVerts,OffNativeTrunkStep.raw,OffNativeTrunkStep.flip,Finset.union_comm]

end
end JSP960.TrueFourCycle
