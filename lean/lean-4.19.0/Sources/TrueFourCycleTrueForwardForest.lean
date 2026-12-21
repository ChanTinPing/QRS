module

public import TrueFourCycleTrueForwardDiscrepancyPath
@[expose] public section

/-! The actual acceptance-difference history supplies a chronological
parent map, not just some unregistered chains. An off-pivot active
mark has an older parent sharing an edge that is discrepant in the
actual intervening graph. -/
namespace JSP960.TrueFourCycle
noncomputable section
variable {E : Type*} [DecidableEq E]

theorem active_delete_ordinal_origin (G : Finset E × Finset E)
    (L : List (SharedDeleteMark E)) (i : ℕ) (T : SharedDeleteMark E)
    (h : (actualActiveDeleteTrace G L)[i]? = some T) :
    ∃ P Q, L=P++T::Q ∧ (actualActiveDeleteTrace G P).length=i ∧
      acceptLeft ((P.foldl commonDeleteStep G).1) T ≠
        acceptRight ((P.foldl commonDeleteStep G).2) T := by
  induction L generalizing G i with
  | nil => simp [actualActiveDeleteTrace] at h
  | cons A L ih =>
    by_cases hA : acceptLeft G.1 A ≠ acceptRight G.2 A
    · cases i with
      | zero =>
        have he : A=T := by simpa [actualActiveDeleteTrace,hA] using h
        subst A
        exact ⟨[],L,rfl,rfl,hA⟩
      | succ i =>
        have he : (actualActiveDeleteTrace (commonDeleteStep G A) L)[i]? = some T := by
          simpa [actualActiveDeleteTrace,hA] using h
        obtain ⟨P,Q,hL,hP,hT⟩ := ih _ _ he
        exact ⟨A::P,Q,by simp only [hL,List.cons_append],
          by simp [actualActiveDeleteTrace,hA,hP],
          by simpa only [List.foldl_cons] using hT⟩
    · have he : (actualActiveDeleteTrace (commonDeleteStep G A) L)[i]? = some T := by
        simpa [actualActiveDeleteTrace,hA] using h
      obtain ⟨P,Q,hL,hP,hT⟩ := ih _ _ he
      exact ⟨A::P,Q,by simp only [hL,List.cons_append],
        by simp [actualActiveDeleteTrace,hA,hP],
        by simpa only [List.foldl_cons] using hT⟩

theorem mem_used_delete_faces (L : List (SharedDeleteMark E)) (e : E) :
    e∈usedDeleteFaces L ↔ ∃ T∈L, e∈T.faces := by
  induction L with
  | nil => simp [usedDeleteFaces]
  | cons T L ih =>
    rw [usedDeleteFaces_cons,Finset.mem_union,ih]
    constructor
    · rintro (h|⟨S,hS,he⟩)
      · exact ⟨T,List.mem_cons_self,h⟩
      · exact ⟨S,List.mem_cons_of_mem _ hS,he⟩
    · rintro ⟨S,hS,he⟩
      rcases List.mem_cons.mp hS with rfl|hS
      · exact Or.inl he
      · exact Or.inr ⟨S,hS,he⟩

theorem active_ordinal_common_mark_has_prior_edge
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length)
    (hSame : ((actualActiveDeleteTrace (H,H) L).get i).onLeft =
      ((actualActiveDeleteTrace (H,H) L).get i).onRight) :
    ∃ (j : Fin (actualActiveDeleteTrace (H,H) L).length),
      j.val < i.val ∧ ¬Disjoint ((actualActiveDeleteTrace (H,H) L).get j).faces
        ((actualActiveDeleteTrace (H,H) L).get i).faces := by
  let T := (actualActiveDeleteTrace (H,H) L).get i
  have hg : (actualActiveDeleteTrace (H,H) L)[i.val]? = some T :=
    List.getElem?_eq_getElem i.isLt
  obtain ⟨P,Q,hL,hLen,hA⟩ := active_delete_ordinal_origin (H,H) L i.val T hg
  let G := P.foldl commonDeleteStep (H,H)
  obtain ⟨e,he,heD⟩ := common_acceptance_diff_reads_a_different_edge G T hSame hA
  have hIn := true_final_difference_in_discrepant_union (H,H) P heD
  have hUsed : e∈usedDeleteFaces (actualActiveDeleteTrace (H,H) P) := by
    simpa only [actualDeleteDifference,Finset.sdiff_self,Finset.empty_union] using hIn
  obtain ⟨U,hU,heU⟩ := (mem_used_delete_faces _ e).mp hUsed
  obtain ⟨j,hj,hGet⟩ := List.mem_iff_getElem.mp hU
  have hLe : j < i.val := by rwa [hLen] at hj
  let z : Fin (actualActiveDeleteTrace (H,H) L).length := ⟨j,hLe.trans i.isLt⟩
  have hPre : actualActiveDeleteTrace (H,H) L =
      actualActiveDeleteTrace (H,H) P ++ actualActiveDeleteTrace G (T::Q) := by
    rw [hL,actualActiveDeleteTrace_append]
  have hZ : (actualActiveDeleteTrace (H,H) L).get z=U := by
    change (actualActiveDeleteTrace (H,H) L)[j]'z.isLt=U
    simp only [hPre,List.getElem_append_left hj,hGet]
  exact ⟨z,hLe,fun hd => Finset.disjoint_left.mp hd (hZ.symm ▸ heU) he⟩

def actualActiveParent (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    Option (Fin (actualActiveDeleteTrace (H,H) L).length) := by
  classical
  exact if h : ((actualActiveDeleteTrace (H,H) L).get i).onLeft =
        ((actualActiveDeleteTrace (H,H) L).get i).onRight then
      some (Classical.choose (active_ordinal_common_mark_has_prior_edge H L i h)) else none

theorem actual_active_parent_certificate (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length)
    (h : actualActiveParent H L i=some j) :
    j.val < i.val ∧ ¬Disjoint ((actualActiveDeleteTrace (H,H) L).get j).faces
      ((actualActiveDeleteTrace (H,H) L).get i).faces := by
  unfold actualActiveParent at h
  split at h
  · next he =>
    have hh := Classical.choose_spec (active_ordinal_common_mark_has_prior_edge H L i he)
    exact (Option.some.inj h) ▸ hh
  · contradiction

theorem actual_active_parent_root_iff (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    actualActiveParent H L i=none ↔
      ((actualActiveDeleteTrace (H,H) L).get i).onLeft ≠
      ((actualActiveDeleteTrace (H,H) L).get i).onRight := by
  classical
  unfold actualActiveParent
  split
  · rename_i hh
    simp only [Option.some_ne_none,false_iff,not_not]
    exact hh
  · rename_i hh
    simp only [true_iff]
    exact hh

def actualActiveAncestry (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    List (Fin (actualActiveDeleteTrace (H,H) L).length) :=
  match _h : actualActiveParent H L i with
  | none => [i]
  | some j => actualActiveAncestry H L j ++ [i]
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i j _h).1

theorem actualActiveAncestry_prefix_at_shared_mark
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i j : Fin (actualActiveDeleteTrace (H,H) L).length)
    (hj : j∈actualActiveAncestry H L i) :
    List.IsPrefix (actualActiveAncestry H L j) (actualActiveAncestry H L i) := by
  cases h : actualActiveParent H L i with
  | none =>
    have hTail : actualActiveAncestry H L i=[i] := by rw [actualActiveAncestry,h]
    rw [hTail,List.mem_singleton] at hj
    subst j
    exact List.prefix_rfl
  | some k =>
    have hTail : actualActiveAncestry H L i=actualActiveAncestry H L k++[i] := by
      rw [actualActiveAncestry,h]
    rw [hTail,List.mem_append,List.mem_singleton] at hj
    rcases hj with hOld|rfl
    · have hPre := actualActiveAncestry_prefix_at_shared_mark H L k j hOld
      rw [hTail]
      exact hPre.trans (List.prefix_append _ _)
    · exact List.prefix_rfl
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i k h).1

theorem actualActiveAncestry_strict
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i : Fin (actualActiveDeleteTrace (H,H) L).length) :
    (actualActiveAncestry H L i).Pairwise (fun a b => a.val < b.val) ∧
      (∀ j∈actualActiveAncestry H L i,j.val ≤ i.val) := by
  cases h : actualActiveParent H L i with
  | none =>
    have hTail : actualActiveAncestry H L i=[i] := by rw [actualActiveAncestry,h]
    simp [hTail]
  | some j =>
    have hTail : actualActiveAncestry H L i=actualActiveAncestry H L j++[i] := by
      rw [actualActiveAncestry,h]
    rw [hTail]
    have hj := (actual_active_parent_certificate H L i j h).1
    obtain ⟨hOrder,hMax⟩ := actualActiveAncestry_strict H L j
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨hOrder,by simp,?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact (hMax a ha).trans_lt hj
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact (hMax _ ha).trans hj.le
      · obtain rfl := List.mem_singleton.mp ha
        exact le_rfl
termination_by i.val
decreasing_by exact (actual_active_parent_certificate H L i j h).1


end
end JSP960.TrueFourCycle

