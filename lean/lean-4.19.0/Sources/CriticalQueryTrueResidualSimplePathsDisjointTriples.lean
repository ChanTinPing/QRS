module

public import CriticalQueryTrueResidualSimplePathsSeedRankZero
public import TerminalDegreeActualForkTriples
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}

theorem p3_actually_disjoint_parent_triples
    (hi : ∀ T∈os,Eligible g T) (c d : Call Root g os L) (get : Address Root g os L→ℝ)
    (fuel : ℕ) (t u : ℝ) (a b : List (OfferType os))
    (hA : pathConditions get fuel c t a) (hB : pathConditions get fuel d u b)
    (hRegC : Regular (physicalCall c)) (hRegD : Regular (physicalCall d))
    (K : Finset ℕ) (hFc : focusInside c K) (hFd : focusInside d K)
    (born : Address Root g os L→ℕ)
    (hBorn : ∀ o∈ancestryAddresses c a++ancestryAddresses d b,BornOver o (born o))
    (hFresh : degreeFreshAlong K ((ancestryAddresses c a++ancestryAddresses d b).map born)) :
    ∃ A B : List (ℕ×ℕ×ℕ),
      A.map Prod.fst=(ancestryAddresses c a).map born ∧
      B.map Prod.fst=(ancestryAddresses d b).map born ∧
      a.map (faceVerts ∘ Subtype.val)=A.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      b.map (faceVerts ∘ Subtype.val)=B.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      degreeDagTriples K (A++B) ∧
      ∀ w∈A++B,edge w.1 w.2.1∈g.toFinset ∧ edge w.1 w.2.2∈g.toFinset := by
  let xs := (ancestryAddresses c a).map born
  let ys := (ancestryAddresses d b).map born
  let U := K∪xs.toFinset
  have hFresh' : degreeFreshAlong K (xs++ys) := by simpa [xs,ys] using hFresh
  have hFa := degree_fresh_append_prefix K xs ys hFresh'
  have hFb := degree_fresh_append_suffix K xs ys hFresh'
  have hBd : focusInside d U := fun e he=>
    ⟨mem_union_left _ (hFd e he).1,mem_union_left _ (hFd e he).2⟩
  obtain ⟨ea,ha⟩:=degree_actual_ancestry_parent_chart hi c get fuel t a hA hRegC K none hFc
    (by simp) born (fun o ho=>hBorn o (List.mem_append_left _ ho)) hFa
  obtain ⟨eb,hb⟩:=degree_actual_ancestry_parent_chart hi d get fuel u b hB hRegD U none hBd
    (by simp) born (fun o ho=>hBorn o (List.mem_append_right _ ho)) hFb
  obtain ⟨A,_,hAx,hAw,hAc,hAe⟩:=degree_parent_chart_causal_triples g K none xs ea _ ha
  obtain ⟨B,_,hBx,hBw,hBc,hBe⟩:=degree_parent_chart_causal_triples g U none ys eb _ hb
  have hKU : K∪(A.map Prod.fst).toFinset=U := by rw [hAx]
  refine ⟨A,B,hAx,hBx,by simpa only [List.map_map] using hAw,
    by simpa only [List.map_map] using hBw,
    degree_dag_append K A B (degree_dag_of_causal K none A hAc)
      (hKU.symm ▸ degree_dag_of_causal U none B hBc),?_⟩
  intro w hw
  rcases List.mem_append.mp hw with hw|hw
  · exact (hAe _ hw).2.2
  · exact (hBe _ hw).2.2

end
end JSP960.TerminalDegreeAdaptive.ManySpines

