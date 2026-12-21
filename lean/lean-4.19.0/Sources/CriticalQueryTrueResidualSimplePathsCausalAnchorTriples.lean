module

public import CriticalQueryTrueResidualSimplePathsOneAnchorPath
public import TerminalDegreeCausalTriples
public import TerminalDegreeActualForkTriples
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits SeedAndAncestors ScaffoldClosure PriorCompetition
open scoped Classical
noncomputable section
theorem path_parent_chart_causal_triples (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (anchors : Finset ℕ)
    (hAnch : ∀ e∈es,¬(e.1∈anchors ∧ e.2∈anchors)) :
    ∃ triples : List (ℕ×ℕ×ℕ),triples.length=zs.length ∧
      triples.map Prod.fst=zs ∧
      os.map faceVerts=triples.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      degreeCausalTriples U last triples ∧
      ∀ v∈triples,
        v.2.1∈U∪zs.toFinset ∧ v.2.2∈U∪zs.toFinset ∧
        edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset ∧ ¬(v.2.1∈anchors ∧ v.2.2∈anchors) := by
  classical
  induction zs generalizing U last es os with
  | nil =>
    cases es <;> cases os
    · exact ⟨[],rfl,rfl,rfl,trivial,by simp⟩
    all_goals contradiction
  | cons z zs ih =>
    cases es with
    | nil => cases os <;> contradiction
    | cons e es =>
      cases os with
      | nil => contradiction
      | cons T os =>
        obtain ⟨tr,hl,hz,ht,hC,hA⟩:=ih (insert z U) (some z) es os h.2 (fun e he=>hAnch e (List.mem_cons_of_mem _ he))
        have hHead := h.1
        refine ⟨(z,e.1,e.2)::tr,by simp [hl],by simp [hz],?_,?_,?_⟩
        · simp only [List.map_cons, List.cons.injEq,ht,and_true]
          rw [hHead.2.2.2.2.2.1]
          ext a
          simp only [mem_insert,mem_singleton]
          tauto
        · exact ⟨⟨hHead.1,hHead.2.1,hHead.2.2.1,hHead.2.2.2.1,hHead.2.2.2.2.1⟩,hC⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl|hw
          · exact ⟨mem_union_left _ hHead.1,mem_union_left _ hHead.2.1,
              hHead.2.2.2.2.2.2.1,hHead.2.2.2.2.2.2.2,hAnch e List.mem_cons_self⟩
          · have hh := hA w hw
            have hIncl : (insert z U)∪zs.toFinset⊆U∪(z::zs).toFinset := by
              intro x hx
              simp only [mem_union,mem_insert,List.toFinset_cons] at hx ⊢
              tauto
            exact ⟨hIncl hh.1,hIncl hh.2.1,hh.2.2⟩
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
theorem p3_disjoint_triples_one_anchor
    (hi : ∀ T∈os,Eligible g T) (c d : Call Root g os L) (get : Address Root g os L→ℝ)
    (fuel : ℕ) (t u : ℝ) (a b : List (OfferType os))
    (hA : pathConditions get fuel c t a) (hB : pathConditions get fuel d u b)
    (hRegC : Regular (physicalCall c)) (hRegD : Regular (physicalCall d))
    (K : Finset ℕ) (hFc : focusInside c K) (hFd : focusInside d K)
    (anchors : Finset ℕ) (hAnch : anchors⊆K)
    (hAvoidC : ∀ e∈(physicalCall c).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (hAvoidD : ∀ e∈(physicalCall d).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (born : Address Root g os L→ℕ)
    (hBorn : ∀ o∈ancestryAddresses c a++ancestryAddresses d b,BornOver o (born o))
    (hFresh : degreeFreshAlong K ((ancestryAddresses c a++ancestryAddresses d b).map born)) :
    ∃ A B : List (ℕ×ℕ×ℕ),
      A.map Prod.fst=(ancestryAddresses c a).map born ∧
      B.map Prod.fst=(ancestryAddresses d b).map born ∧
      a.map (faceVerts ∘ Subtype.val)=A.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      b.map (faceVerts ∘ Subtype.val)=B.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      degreeDagTriples K (A++B) ∧
      ∀ w∈A++B,edge w.1 w.2.1∈g.toFinset ∧ edge w.1 w.2.2∈g.toFinset ∧ ¬(w.2.1∈anchors ∧ w.2.2∈anchors) := by
  let xs := (ancestryAddresses c a).map born
  let ys := (ancestryAddresses d b).map born
  let U := K∪xs.toFinset
  have hFresh' : degreeFreshAlong K (xs++ys) := by simpa [xs,ys] using hFresh
  have hFa := degree_fresh_append_prefix K xs ys hFresh'
  have hFb := degree_fresh_append_suffix K xs ys hFresh'
  have hBd : focusInside d U := fun e he=>
    ⟨mem_union_left _ (hFd e he).1,mem_union_left _ (hFd e he).2⟩
  obtain ⟨ea,ha,hA'⟩:=path_parent_chart_one_anchor hi c get fuel t a hA hRegC K none hFc anchors hAnch hAvoidC
    (by simp) born (fun o ho=>hBorn o (List.mem_append_left _ ho)) hFa
  obtain ⟨eb,hb,hB'⟩:=path_parent_chart_one_anchor hi d get fuel u b hB hRegD U none hBd anchors (fun _ hy=>mem_union_left _ (hAnch hy)) hAvoidD
    (by simp) born (fun o ho=>hBorn o (List.mem_append_right _ ho)) hFb
  obtain ⟨A,_,hAx,hAw,hAc,hAe⟩:=path_parent_chart_causal_triples g K none xs ea _ ha anchors hA'
  obtain ⟨B,_,hBx,hBw,hBc,hBe⟩:=path_parent_chart_causal_triples g U none ys eb _ hb anchors hB'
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

