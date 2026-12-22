module

public import TrueFourCycleConeOnlyFaces
@[expose] public section

/-! The long preplanted path need not be paid by its entire length
in the cavity error. At any one physical edge, at most two enabled
declared core faces can be removed. This bound is on the real
catalogue, not only the path graph of abstract occurrences. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 850000 in
theorem cone_path_native_bans_per_edge
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i,a≠xs i) (hL : 3≤L)
    (seed : Finset Edge) (hSeed : conePathSeed a xs ⊆ seed)
    (F : Finset Offer) (e : Edge) (hE : e.1≠e.2)
    (hFaces : ∀ T ∈ F, e ∈ faceEdges T ∧ faceEdges T ⊆ conePathCore a xs ∧ enabled seed T=true) :
    F.card ≤ 2 := by
  classical
  let w := if e.1=a then e.2 else e.1
  have hw : w≠a := by
    by_cases h1 : e.1=a
    · have hh : e.2≠a := fun h => hE (h1.trans h.symm)
      simp [w,h1,hh]
    · simp [w,h1]
  have hW (T : Offer) (hT : T∈F) : w∈faceVerts T := by
    obtain ⟨h1,h2⟩ := face_edge_endpoints (hFaces T hT).1
    unfold w
    split
    · exact h2
    · exact h1
  have hK (T : Offer) (hT : T∈F) :
      ∃ j : Fin L, faceVerts T={a,xs j.castSucc,xs j.succ} :=
    only_declared_path_faces_are_enabled a xs ha hL T seed hSeed (hFaces T hT).2.1 (hFaces T hT).2.2
  let K (T : Offer) : Fin L := if h : T∈F then Classical.choose (hK T h)
    else ⟨0,by omega⟩
  have hKV (T : Offer) (hT : T∈F) : faceVerts T={a,xs (K T).castSucc,xs (K T).succ} := by
    simpa only [K,dite_eq_left hT] using Classical.choose_spec (hK T hT)
  have hPoss (T : Offer) (hT : T∈F) :
      w=xs (K T).castSucc ∨ w=xs (K T).succ := by
    have hk := hW T hT
    rw [hKV T hT] at hk
    simpa only [Finset.mem_insert,Finset.mem_singleton,hw,false_or] using hk
  by_cases hF : F.Nonempty
  · obtain ⟨T,hT⟩ := hF
    obtain ⟨i,hi⟩ : ∃ i : Fin (L+1), w=xs i := by
      rcases hPoss T hT with h|h
      · exact ⟨(K T).castSucc,h⟩
      · exact ⟨(K T).succ,h⟩
    let I : Finset ℕ := {i.val,i.val-1}
    have hSub (U : Offer) (hU : U∈F) : (K U).val∈I := by
      rcases hPoss U hU with h|h
      · have he : i=(K U).castSucc := xs.injective (hi.symm.trans h)
        change (K U).val∈({i.val,i.val-1}:Finset ℕ)
        have hval : (K U).val=i.val := (congrArg Fin.val he).symm
        rw [hval]
        exact Finset.mem_insert_self _ _
      · have he : i=(K U).succ := xs.injective (hi.symm.trans h)
        have hv : i.val=(K U).val+1 := congrArg Fin.val he
        have hh : (K U).val=i.val-1 := by omega
        rw [hh]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hInj (U : Offer) (hU : U∈F) (V : Offer) (hV : V∈F)
        (he : (K U).val=(K V).val) : U=V := by
      have he' : K U=K V := Fin.ext he
      apply offer_eq_of_verts_eq
      rw [hKV U hU,hKV V hV,he']
    refine (Finset.card_le_card_of_injOn (fun T => (K T).val) hSub hInj).trans ?_
    exact (Finset.card_insert_le _ _).trans (by simp)
  · have hEmpty : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hEmpty]

theorem cone_path_native_and_marked_bans_per_edge
    {L : ℕ} (a : ℕ) (xs : Fin (L+1) ↪ ℕ) (ha : ∀ i,a≠xs i) (hL : 3≤L)
    (seed : Finset Edge) (hSeed : conePathSeed a xs ⊆ seed)
    (F M : Finset Offer) (e : Edge) (hE : e.1≠e.2)
    (hFaces : ∀ T ∈ F, e ∈ faceEdges T ∧ faceEdges T ⊆ conePathCore a xs ∧ enabled seed T=true) :
    (F ∪ M).card ≤ 2+M.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right
    (cone_path_native_bans_per_edge a xs ha hL seed hSeed F e hE hFaces) _)

end
end JSP960.TrueFourCycle

