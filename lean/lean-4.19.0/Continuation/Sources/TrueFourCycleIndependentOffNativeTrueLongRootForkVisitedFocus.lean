module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkExactGraft
public import BookPrivateCavitySameMStaticTrueDegreeGateSpineVisits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_root_link_child_split (q : Offer) (x s y : ℕ)
    (hF : faceVerts q={x,s,y}) (hxs : x≠s) (hxy : x≠y) (hsy : s≠y)
    (e : Edge) (he : e∈degreeGateFirstChildren (edge x s) q) :
    e=edge x y ∨ e=edge s y := by
  have hQ : faceEdges q={edge x s,edge x y,edge s y} := by
    have hx : x∈faceVerts q := by rw [hF]; simp
    have hs : s∈faceVerts q := by rw [hF]; simp
    have hy : y∈faceVerts q := by rw [hF]; simp
    exact faceEdges_eq_of_three hx hs hy hxs hxy hsy
  obtain ⟨heN,heF⟩ := mem_erase.mp he
  change e∈faceEdges q at heF
  rw [hQ] at heF
  simp only [mem_insert,mem_singleton] at heF
  exact heF.elim (fun h=>False.elim (heN h)) id

/-- Exactly the visited sibling rows are needed, not the whole
descendant subtree. Every visited focus is an actual spoke or
one of the actual arm rim edges. -/
theorem off_native_clean_root_visited_focus
    (x s : ℕ) (L : List ℕ) (W O : DegreeGateWord)
    (hW : OffShortAliasRimTrace x s L W)
    (hND : (s::L).Nodup) (hx : x∉s::L)
    (hO : DegreeGateSpineVisits (edge x s) W O) :
    (∃ u∈s::L,degreeGateWordEnd (edge x s) O=edge x u) ∨
      degreeGateWordEnd (edge x s) O∈offShortAliasRimPathEdges (s::L) := by
  induction L generalizing s W O with
  | nil =>
    cases W with
    | nil =>
      change O=[] at hO
      subst O
      exact Or.inl ⟨s,List.mem_cons_self,rfl⟩
    | cons w W => simp [OffShortAliasRimTrace] at hW
  | cons y L ih =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hW
    | cons w W =>
      rcases w with ⟨q,e⟩
      obtain ⟨hF,he,hsy,hTail⟩ := hW
      change e=edge x y at he
      subst e
      have hxs : x≠s := fun h=>hx (h ▸ List.mem_cons_self)
      have hxy : x≠y := fun h=>hx (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hO with rfl|⟨u,hu,rfl⟩|⟨P,rfl,hP⟩
      · exact Or.inl ⟨s,List.mem_cons_self,rfl⟩
      · rcases off_native_root_link_child_split q x s y hF hxs hxy hsy u hu with rfl|rfl
        · exact Or.inl ⟨y,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩
        · exact Or.inr (mem_insert_self _ _)
      · have hEnd : degreeGateWordEnd (edge x s) ((q,edge x y)::P)=
            degreeGateWordEnd (edge x y) P := by
          simpa using degree_gate_word_end_append (edge x s) [(q,edge x y)] P
        rw [hEnd]
        rcases ih y W P hTail (List.nodup_cons.mp hND).2 (fun h=>hx (List.mem_cons_of_mem _ h)) hP with h|h
        · obtain ⟨u,hu,he⟩ := h
          exact Or.inl ⟨u,List.mem_cons_of_mem _ hu,he⟩
        · exact Or.inr (mem_insert_of_mem h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
