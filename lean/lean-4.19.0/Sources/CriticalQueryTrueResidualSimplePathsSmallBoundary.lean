module

public import CriticalQueryTrueResidualSimplePathsSuffixLift
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation
open scoped Classical
noncomputable section

def p3SuffixParents (ts : List (ℕ×ℕ×ℕ)) : Finset ℕ :=
  ((ts.map fun w=>w.2.1).toFinset) ∪ ((ts.map fun w=>w.2.2).toFinset)

def p3SmallBoundary (ts : List (ℕ×ℕ×ℕ)) (z y : ℕ) : Finset ℕ :=
  (p3SuffixParents ts ∪ {z,y}) \ (ts.map Prod.fst).toFinset

theorem p3_small_boundary_fin (U : Finset ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeDagTriples U ts) (d z y : ℕ)
    (hz : z∈U ∨ z∈ts.map Prod.fst) (hy : y∈U ∨ y∈ts.map Prod.fst) :
    let S := ts.drop d
    let B := p3SmallBoundary S z y
    B.card≤2*S.length+2 ∧ B⊆U∪((ts.take d).map Prod.fst).toFinset ∧
      degreeDagTriples B S ∧ z∈B.toList++S.map Prod.fst ∧ y∈B.toList++S.map Prod.fst := by
  classical
  dsimp only
  let S := ts.drop d
  let E := U∪((ts.take d).map Prod.fst).toFinset
  let B := p3SmallBoundary S z y
  have hD : degreeDagTriples E S := degree_dag_suffix U _ _ (by simpa [S] using h)
  have hC : ∀ x∈p3SuffixParents S ∪ {z,y}, x∈B∪(S.map Prod.fst).toFinset := by
    intro x hx
    by_cases hx' : x∈(S.map Prod.fst).toFinset
    · exact mem_union_right _ hx'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  have hMark (x : ℕ) (hx : x∈U ∨ x∈ts.map Prod.fst) :
      x∈E∪(S.map Prod.fst).toFinset := by
    rcases hx with hh|hh
    · exact mem_union_left _ (mem_union_left _ hh)
    · rw [←List.take_append_drop d ts,List.map_append,List.mem_append] at hh
      exact (hh.imp (fun hv=>mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr hv)))
        (fun hv=>mem_union_right _ (List.mem_toFinset.mpr hv))).elim id id
  have hBound : B.card≤2*S.length+2 := by
    have h0 : B.card≤(p3SuffixParents S ∪ {z,y}).card := card_le_card sdiff_subset
    have hh := card_union_le (p3SuffixParents S) ({z,y}:Finset ℕ)
    have h1 := card_union_le ((S.map fun w=>w.2.1).toFinset) ((S.map fun w=>w.2.2).toFinset)
    have h2 : (S.map (fun w=>w.2.1)).toFinset.card≤S.length :=
      (List.toFinset_card_le _).trans_eq (List.length_map ..)
    have h3 : (S.map (fun w=>w.2.2)).toFinset.card≤S.length :=
      (List.toFinset_card_le _).trans_eq (List.length_map ..)
    have h4 : ({z,y}:Finset ℕ).card≤2 := (card_insert_le _ _).trans (by simp)
    unfold p3SuffixParents at hh h0
    omega
  have hSub : B⊆E := by
    intro x hx
    obtain ⟨hp,hn⟩:=mem_sdiff.mp hx
    rcases mem_union.mp hp with hp|hm
    · have hb' : ∃ w∈S,w.2.1=x ∨ w.2.2=x := by
        rcases mem_union.mp hp with hp|hp
        · obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
          exact ⟨w,hw,Or.inl he⟩
        · obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
          exact ⟨w,hw,Or.inr he⟩
      obtain ⟨w,hw,hxy⟩:=hb'
      obtain ⟨i,hi,he⟩:=List.getElem_of_mem hw
      subst w
      have hP := degree_dag_indexed E S hD ⟨i,hi⟩
      have hx' : x∈E∪((S.take i).map Prod.fst).toFinset :=
        hxy.elim (fun e=>e ▸ hP.1) (fun e=>e ▸ hP.2.1)
      exact (mem_union.mp hx').resolve_right
        (fun hv=>hn (List.mem_toFinset.mpr (List.mem_map.mpr (by
          obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
          exact ⟨w,List.mem_of_mem_take hw,he⟩))))
    · have hh : x=z ∨ x=y := by simpa using hm
      rcases hh with rfl|rfl
      · exact (mem_union.mp (hMark _ hz)).resolve_right hn
      · exact (mem_union.mp (hMark _ hy)).resolve_right hn
  have hDag := degree_dag_replace_boundary E B S hD
    (fun x hx hx'=> (mem_sdiff.mp hx').2 (List.mem_toFinset.mpr hx)) (by
      intro w hw
      exact ⟨hC _ (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩)))),
        hC _ (mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))))⟩)
  refine ⟨hBound,hSub,hDag,?_,?_⟩
  · exact List.mem_append.mpr ((mem_union.mp (hC z (mem_union_right _ (by simp)))).imp mem_toList.mpr List.mem_toFinset.mp)
  · exact List.mem_append.mpr ((mem_union.mp (hC y (mem_union_right _ (by simp)))).imp mem_toList.mpr List.mem_toFinset.mp)

end
end JSP960.TerminalDegreeAdaptive.ManySpines

