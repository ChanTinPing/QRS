module

public import BookJointSurvivalBlockContext
@[expose] public section

/-! An actual reached canonical native step gives a passing, fully
verified AssayEvidence on the same (possibly stopped) physical tape. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog PhysicalInvocation
open scoped List

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem fresh_actual_entry_mem_firstIntro {seen : Finset ℕ}
    {u w : List (Action C O)} {c : C} {o : O}
    (hNew : (visit P c o).third ∉ advance P seen u) :
    visit P c o ∈ firstIntroductions seen (timelineVisits P (u++Action.invoke c o::w)) := by
  rw [advance_eq_seenAfter] at hNew
  change (visit P c o).third ∉ seenAfter seen (timelineVisits P u) at hNew
  simp only [timelineVisits_append,firstIntroductions_append,timelineVisits_invoke_cons,
    firstIntroductions,ite_eq_right hNew,List.mem_append,List.mem_cons]
  exact Or.inr (Or.inl trivial)

theorem Chronology.actual_fresh_owner_type
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full u w : List (Action C O)} {c : C} {o : O}
    (h : Chronology P seen full) (heq : full = u++Action.invoke c o::w)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (firstIntroductions seen (timelineVisits P full)).length)
    (hFresh : (visit P c o).third ∉ advance P seen u) :
    let L := h.birthLog P hHost hCanon hSeed
    (visit P c o).third = L.label i → ∀ b, L.ownsType (L.bornEdge i b) (P.kind o) := by
  intro L hLab b
  have hv : visit P c o ∈ firstIntroductions seen (timelineVisits P full) :=
    heq.symm ▸ fresh_actual_entry_mem_firstIntro P hFresh
  obtain ⟨j,hj,hjV⟩ := List.mem_iff_getElem.mp hv
  have hJ : (firstIntroductions seen (timelineVisits P full)).get ⟨j,hj⟩ = visit P c o := hjV
  have hEq : L.label ⟨j,hj⟩ = L.label i := (congrArg PivotVisit.third hJ).trans hLab
  have hFin := L.labelInj hEq
  have hJi : (firstIntroductions seen (timelineVisits P full)).get i = visit P c o :=
    (congrArg (fun k => (firstIntroductions seen (timelineVisits P full)).get k) hFin.symm).trans hJ
  have hCall := (heq ▸ h : Chronology P seen (u++Action.invoke c o::w)).at_invoke P
  have hSpec := visit_spec P hCall.1
  refine ⟨i,b,rfl,?_⟩
  rw [← hSpec.1,← hJi]
  exact PivotVisit.verts _

theorem canonical_catalog_type_injective {Root : Type*} {L : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T) :
    let P := actualPresentation Root g os L hinit
    ∀ c o p, o ∈ P.catalog c → p ∈ P.catalog c → P.kind o = P.kind p → o = p := by
  intro P c o p ho hp hEq
  exact Prod.ext ((catalog_mem.mp ho).1.trans (catalog_mem.mp hp).1.symm) (Subtype.ext hEq)

section Canonical
variable {Root : Type*} {L : ℕ}

theorem canonical_native_evidence_in_stopped_book
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (fuel : ℕ) (t : ℝ)
    (cs : List (Call Root g os L)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, fuel + c.history.back.length ≤ L+1)
    {xs zs : List (Action (Call Root g os L) (Address Root g os L))}
    (hPref : (timedBook (fun o => prio o.2.1) catalog nextCall fuel t cs).1 = xs++zs)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers) :
    let P₀ := actualPresentation Root g os L hinit
    let get : Address Root g os L → ℝ := prio ∘ P₀.kind
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H := ((hPref ▸ timedBook_safe P₀ get fuel t cs seen hRoots :
      Chronology P₀ seen (xs++zs)).prefix P₀)
    let snapshot := H.birthLog P₀ hHost hCanon hSeed
    let M := snapshot.repairMarks offers
    let F := snapshot.asResourceForest.chainForest M
    ∀ (i j : Fin (firstIntroductions seen (timelineVisits P₀ xs)).length) (b d : Bool),
      F.step (snapshot.bornEdge j d) (snapshot.bornEdge i b) →
      j ∉ snapshot.retainedTwins M →
      ∃ (A : Offer) (fuel' : ℕ) (root : Call Root g os L),
        fuel' ≤ fuel ∧ snapshot.ownsType (snapshot.bornEdge i b) A ∧
        (timed get catalog nextCall fuel' root (prio A)).2 = true ∧
        ∃ evidence : AssayEvidence P₀ snapshot offers M xs,
          evidence.root = root ∧
          evidence.block = (timed get catalog nextCall fuel' root (prio A)).1 ∧
          evidence.port.focus = {snapshot.bornEdge j false,snapshot.bornEdge j true} := by
  intro P₀ get hHost H snapshot M F i j b d hStep hT
  let hc := (hPref ▸ timedBook_causal get catalog nextCall fuel t cs ({c | c ∈ cs},∅)
    (fun _ h => h) : Causal P₀.next ({c | c ∈ cs},∅) (xs++zs)).prefix
  obtain ⟨u,v,c,o,hx,hLab,hFresh,hFocus,T₀,hParent,hBirth⟩ :=
    H.native_pair_at_chain_link P₀ hHost hc hCanon hSeed hEnabled hRootSeed offers hO i j b d hStep hT
  have hActual := H.actual_fresh_owner_type P₀ hHost hx hCanon hSeed i hFresh hLab b
  have hm : Action.invoke c o ∈ xs := hx.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨k,hk,early,gap,late,hPass,he⟩ := timedBook_stopped_preceding_block get catalog nextCall
    fuel t cs xs (timed_canonical_book_nodup get fuel t cs hDistinct hDepth) ⟨zs,hPref.symm⟩ hm
  let localBlock := (timed get catalog nextCall k c (get o)).1
  have hEq : xs = early++(localBlock++(gap++Action.invoke c o::late)) := by
    simpa only [List.append_assoc] using he
  let ev := AssayEvidence.native_pair P₀ snapshot offers hFocus hParent hBirth hStep hT hActual prio k
    (H.block_context P₀ hHost hc hEq hCanon hSeed hEnabled hRootSeed offers hO)
    (canonical_catalog_type_injective hinit)
  exact ⟨P₀.kind o,k,c,hk,hActual,hPass,ev,rfl,rfl,rfl⟩

end Canonical
end JSP960.BookJointSurvival.Timeline
