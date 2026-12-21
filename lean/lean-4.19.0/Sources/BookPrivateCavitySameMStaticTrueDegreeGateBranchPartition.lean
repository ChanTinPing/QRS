module

public import BookPrivateCavitySameMStaticTrueDegreeGateWordScan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_prefix_profile (base : Edge) (head : DegreeGateWord) (parentType : Offer)
    (child : Edge) (t : DegreeGateWord×Offer)
    (hNo : t≠(head,parentType)) (u : DegreeGateWord)
    (hu : u∈degreeGateOfferWordProfile base t.1 t.2) :
    List.IsPrefix (head++[(parentType,child)]) u ↔
      List.IsPrefix (head++[(parentType,child)]) t.1 := by
  unfold degreeGateOfferWordProfile at hu
  rcases mem_insert.mp hu with rfl|hu
  · rfl
  obtain ⟨e,_,rfl⟩ := mem_image.mp hu
  constructor
  · intro H
    by_cases hL : (head++[(parentType,child)]).length≤t.1.length
    · exact (List.isPrefix_append_of_length hL).mp H
    · have hLen := H.length_le
      simp only [List.length_append,List.length_singleton] at hL hLen
      have hEq : head++[(parentType,child)]=t.1++[(t.2,e)] :=
        H.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)
      obtain ⟨h1,h2⟩ := List.append_inj' hEq (by simp)
      have h2' : (parentType,child)=(t.2,e) := List.cons.inj h2 |>.1
      exact False.elim (hNo (Prod.ext h1.symm (congrArg Prod.fst h2').symm))
  · intro H
    exact H.trans (List.prefix_append _ _)

set_option maxHeartbeats 700000 in
/-- Outside the suppressed birth occurrence each candidate lies
entirely inside or entirely outside a designated child subtree. -/
theorem degree_gate_wordscan_child_component (base : Edge) (head : DegreeGateWord)
    (parentType : Offer) (child : Edge) (A : List (DegreeGateWord×Offer))
    (hA : (head,parentType)∉A) (G H : Finset DegreeGateWord)
    (hG : ∀ u,List.IsPrefix (head++[(parentType,child)]) u → (u∈G↔u∈H)) :
    ∀ u,List.IsPrefix (head++[(parentType,child)]) u →
      (u∈degreeGateWordScan base A G ↔ u∈degreeGateWordScan base
        (A.filter fun t=>decide (List.IsPrefix (head++[(parentType,child)]) t.1)) H) := by
  let W := head++[(parentType,child)]
  have hA' : (head,parentType)∉A := hA
  clear hA
  induction A generalizing G H with
  | nil => exact hG
  | cons t A ih =>
    have ht : t≠(head,parentType) := fun h=>hA' (by simp [h])
    have hr : (head,parentType)∉A := fun h=>hA' (by simp [h])
    let F := degreeGateOfferWordProfile base t.1 t.2
    by_cases hp : List.IsPrefix W t.1
    · have hSub (u : DegreeGateWord) (hu : u∈F) : List.IsPrefix W u :=
        (degree_gate_prefix_profile base head parentType child t ht u hu).mpr hp
      have hh : F⊆G↔F⊆H :=
        ⟨fun z u hu=>(hG u (hSub u hu)).mp (z hu),
         fun z u hu=>(hG u (hSub u hu)).mpr (z hu)⟩
      have ha (u : DegreeGateWord) (hu : List.IsPrefix W u) :
          u∈degreeGateWordStep base G t ↔ u∈degreeGateWordStep base H t := by
        change (u∈if F⊆G then G\F else G) ↔ (u∈if F⊆H then H\F else H)
        by_cases hg : F⊆G
        · rw [if_pos hg,if_pos (hh.mp hg)]
          simp [mem_sdiff,hG u hu]
        · rw [if_neg hg,if_neg (fun h=>hg (hh.mpr h))]
          exact hG u hu
      have hp' : List.IsPrefix (head++[(parentType,child)]) t.1 := hp
      have hFilter : (t::A).filter (fun p=>decide (List.IsPrefix (head++[(parentType,child)]) p.1)) =
          t::A.filter (fun p=>decide (List.IsPrefix (head++[(parentType,child)]) p.1)) := by
        simp [List.filter_cons,hp']
      rw [hFilter]
      exact ih _ _ ha hr
    · have hDis (u : DegreeGateWord) (hu : List.IsPrefix W u) : u∉F := fun h =>
        hp ((degree_gate_prefix_profile base head parentType child t ht u h).mp hu)
      have ha (u : DegreeGateWord) (hu : List.IsPrefix W u) :
          u∈degreeGateWordStep base G t ↔ u∈H := by
        change (u∈if F⊆G then G\F else G) ↔ u∈H
        split <;> simp [mem_sdiff,hDis u hu,hG u hu]
      have hp' : ¬List.IsPrefix (head++[(parentType,child)]) t.1 := hp
      have hFilter : (t::A).filter (fun p=>decide (List.IsPrefix (head++[(parentType,child)]) p.1)) =
          A.filter (fun p=>decide (List.IsPrefix (head++[(parentType,child)]) p.1)) := by
        simp [List.filter_cons,hp']
      rw [hFilter]
      exact ih _ _ ha hr
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
