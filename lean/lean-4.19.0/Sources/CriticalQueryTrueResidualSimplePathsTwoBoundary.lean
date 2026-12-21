module

public import CriticalQueryTrueResidualSimplePathsSmallBoundary
public import TerminalDegreeFixedEarlyFoci
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation
open scoped Classical List
noncomputable section

theorem p3_late_boundary_cover_two
    (H A B : List (ℕ×ℕ×ℕ)) (d z y : ℕ)
    (C D : Finset ℕ) (hC : C.card≤4) (hD : D.card≤4)
    (hL : ∀ v∈(H++A).drop d,
      v.2.1∈C∪(((H++A).drop d).map Prod.fst).toFinset ∧
      v.2.2∈C∪(((H++A).drop d).map Prod.fst).toFinset)
    (hR : ∀ v∈(H++B).drop (min d H.length+(d-H.length-A.length)),
      v.2.1∈D∪(((H++B).drop (min d H.length+(d-H.length-A.length))).map Prod.fst).toFinset ∧
      v.2.2∈D∪(((H++B).drop (min d H.length+(d-H.length-A.length))).map Prod.fst).toFinset) :
    let S := (H++A++B).drop d
    p3SmallBoundary S z y ⊆ C∪D∪{z,y} ∧
    (p3SmallBoundary S z y).card≤10 := by
  dsimp only
  let S := (H++A++B).drop d
  let F := H.drop d
  let X := A.drop (d-H.length)
  let Y := B.drop (d-H.length-A.length)
  have hS : S=(F++X)++Y := by
    dsimp only [S,F,X,Y]
    rw [List.drop_append_eq_append_drop,List.length_append,List.drop_append_eq_append_drop,Nat.sub_sub]
  have hX : (H++A).drop d=F++X := List.drop_append_eq_append_drop
  have hY : (H++B).drop (min d H.length+(d-H.length-A.length))=F++Y :=
    degree_fork_drop_right H A B d
  rw [hX] at hL
  rw [hY] at hR
  have hIn (s) (hs : s∈S) : s∈F++X ∨ s∈F++Y := by
    rw [hS] at hs
    exact (List.mem_append.mp hs).imp id (List.mem_append_right _)
  have hEdge (p : ℕ) (hp : p∈p3SuffixParents S) :
      p∈C∪D ∨ p∈(S.map Prod.fst).toFinset := by
    have hp' : ∃ w∈S,w.2.1=p ∨ w.2.2=p := by
      rcases mem_union.mp hp with h|h
      · obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
        exact ⟨w,hw,Or.inl he⟩
      · obtain ⟨w,hw,he⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
        exact ⟨w,hw,Or.inr he⟩
    obtain ⟨w,hw,he⟩:=hp'
    rcases hIn w hw with hu|hu
    · obtain ⟨h₁,h₂⟩:=hL w hu
      have hM : p∈C∪((F++X).map Prod.fst).toFinset := he.elim (· ▸ h₁) (· ▸ h₂)
      refine (mem_union.mp hM).imp (mem_union_left _) ?_
      rw [hS,List.map_append,List.map_append]
      intro h
      have hh : p∈(((F++X).map Prod.fst)++Y.map Prod.fst).toFinset :=
        List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (by simpa only [List.map_append] using h)))
      simpa only [List.map_append] using hh
    · obtain ⟨h₁,h₂⟩:=hR w hu
      have hM : p∈D∪((F++Y).map Prod.fst).toFinset := he.elim (· ▸ h₁) (· ▸ h₂)
      refine (mem_union.mp hM).imp (mem_union_right _) ?_
      rw [hS,List.map_append,List.map_append]
      rw [List.map_append] at *
      intro h
      rcases List.mem_append.mp (List.mem_toFinset.mp h) with ht|ht
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ ht))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ ht)
  have hb : p3SmallBoundary S z y ⊆ C∪D∪{z,y} := by
    intro p hp
    obtain ⟨ha,hn⟩:=mem_sdiff.mp hp
    exact (mem_union.mp ha).elim (fun hm=>mem_union_left _ ((hEdge p hm).resolve_right hn))
      (mem_union_right _)
  refine ⟨hb,?_⟩
  change (p3SmallBoundary S z y).card≤10
  have h0 := card_le_card hb
  have h1 := card_union_le C D
  have h2 := card_union_le (C∪D) ({z,y}:Finset ℕ)
  have h3 : ({z,y}:Finset ℕ).card≤2 := (card_insert_le _ _).trans (by simp)
  omega

end
end JSP960.TerminalDegreeAdaptive.ManySpines

