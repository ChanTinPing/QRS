module

public import TerminalDegreeClippedForkReach
public import TerminalDegreeLongActualExtraCount
@[expose] public section

/-! Reducing the frozen parent roster of a late chart. Every earlier
vertex irrelevant to the surviving paths is erased; neither the
late birth set nor the marked parent DAG changes. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookJointSurvival
noncomputable section

theorem degree_dag_suffix (U : Finset ℕ) (a b : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U (a++b)) :
    degreeDagTriples (U∪(a.map Prod.fst).toFinset) b := by
  classical
  induction a generalizing U with
  | nil => simpa using h
  | cons x xs ih =>
    have hh := ih (insert x.1 U) h.2
    have hR : insert x.1 U∪(xs.map Prod.fst).toFinset =
        U∪((x::xs).map Prod.fst).toFinset := by
      ext v
      simp only [mem_union,mem_insert,List.map_cons,List.toFinset_cons]
      tauto
    rwa [hR] at hh

theorem degree_dag_replace_boundary (U V : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts)
    (hV : ∀ x∈ts.map Prod.fst,x∉V)
    (hCover : ∀ x∈ts, x.2.1∈V∪(ts.map Prod.fst).toFinset ∧ x.2.2∈V∪(ts.map Prod.fst).toFinset) :
    degreeDagTriples V ts := by
  classical
  induction ts generalizing U V with
  | nil => trivial
  | cons a as ih =>
    have hU := (degree_fresh_labels U _ (degree_dag_fresh U _ h)).2
    have hBorn (x : ℕ) (hx : x∈U) : x∉((a::as).map Prod.fst).toFinset :=
      fun hh=>hU x (List.mem_toFinset.mp hh) hx
    have hA := hCover a List.mem_cons_self
    have hD : a.1∉V := hV a.1 (by simp)
    refine ⟨⟨(mem_union.mp hA.1).resolve_right (hBorn _ h.1.1),
      (mem_union.mp hA.2).resolve_right (hBorn _ h.1.2.1),hD,h.1.2.2.2⟩,
      ih (insert a.1 U) (insert a.1 V) h.2 ?_ ?_⟩
    · intro x hx hh
      rcases mem_insert.mp hh with hEq|hm
      · exact (List.nodup_cons.mp (degree_fresh_labels U _ (degree_dag_fresh U _ h)).1).1 (hEq ▸ hx)
      · exact hV x (List.mem_cons_of_mem _ hx) hm
    · intro x hx
      have hE := hCover x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons,List.toFinset_cons,mem_union,mem_insert] at hE ⊢
      tauto

theorem degree_dag_clip_change_boundary
    (U V : Finset ℕ) (ts : List (ℕ×ℕ×ℕ)) (d : ℕ)
    (h : degreeDagTriples U ts)
    (hV : ∀ x∈(ts.drop d).map Prod.fst,x∉V)
    (hCover : ∀ x∈ts.drop d,
      x.2.1∈V∪((ts.drop d).map Prod.fst).toFinset ∧ x.2.2∈V∪((ts.drop d).map Prod.fst).toFinset) :
    degreeDagTriples V (ts.drop d) := by
  apply degree_dag_replace_boundary (U∪((ts.take d).map Prod.fst).toFinset) V _
  · exact degree_dag_suffix U _ _ (by simpa using h)
  · exact hV
  · exact hCover

theorem degree_boundary_cover_from_focuses (A B C marks : Finset ℕ)
    (ts : List (ℕ×ℕ×ℕ))
    (hA : A.card≤4) (hB : B.card≤4) (hC : C.card≤4) (hM : marks.card≤2)
    (h : ∀ x∈ts,
        x.2.1∈(A∪B∪C)∪(ts.map Prod.fst).toFinset ∧
        x.2.2∈(A∪B∪C)∪(ts.map Prod.fst).toFinset) :
    let U := (A∪B∪C∪marks) \ (ts.map Prod.fst).toFinset
    U.card≤14 ∧
      (∀ x∈ts.map Prod.fst,x∉U) ∧
      (∀ x∈ts,x.2.1∈U∪(ts.map Prod.fst).toFinset ∧
        x.2.2∈U∪(ts.map Prod.fst).toFinset) ∧
      (∀ x∈marks,x∈U∪(ts.map Prod.fst).toFinset) := by
  classical
  dsimp only
  let V := A∪B∪C∪marks
  let L := (ts.map Prod.fst).toFinset
  let U := V \ L
  have hUnion : V⊆U∪L := by
    intro x hx
    by_cases hh : x∈L
    · exact mem_union_right _ hh
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩)
  have hBnd : U.card≤14 := by
    have h1 := card_union_le A B
    have h2 := card_union_le (A∪B) C
    have h3 := card_union_le (A∪B∪C) marks
    have h4 : U.card≤(A∪B∪C∪marks).card := card_le_card sdiff_subset
    omega
  refine ⟨hBnd,?_,?_,?_⟩
  · intro x hx hh
    exact (mem_sdiff.mp hh).2 (List.mem_toFinset.mpr hx)
  · intro x hx
    obtain ⟨ha,hb⟩:=h x hx
    exact ⟨(mem_union.mp ha).elim (fun hh=>hUnion (mem_union_left _ hh)) (mem_union_right _),
      (mem_union.mp hb).elim (fun hh=>hUnion (mem_union_left _ hh)) (mem_union_right _)⟩
  · exact fun x hx=>hUnion (mem_union_right _ hx)

#print axioms degree_dag_clip_change_boundary
#print axioms degree_boundary_cover_from_focuses
end
end JSP960.TerminalDegreeAdaptive
