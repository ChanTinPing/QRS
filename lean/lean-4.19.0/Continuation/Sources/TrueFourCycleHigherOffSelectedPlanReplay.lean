module

public import TrueFourCycleHigherOffSelectedSignedProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_replay_actual_least_plan {O C : Type*} {os : List Offer} {W : ℕ}
    (kind : O→OfferType os) (r : OfferType os×Fin W→ℝ) (active : Finset (Fin 4))
    (shared : Fin W) (privateSlot : Fin 4→Fin W)
    (catalog : C→List O) (next : O→C) (fuel : ℕ) (root : Fin 4→C) (t : ℝ)
    (picked : Fin 4) :
    let run := fun (x : OfferType os×Fin W→ℝ) (i : Fin 4) (b : Bool) =>
      timed (higherOffSelectedGet kind x (if b then privateSlot i else shared)) catalog next fuel (root i) t
    let trace := fun j : Fin 4×Bool => (run r j.1 j.2).1
    let mask := fun i => higherOffReadTable (fun o=>(kind o).val) trace i false ∪
        higherOffReadTable (fun o=>(kind o).val) trace i true
    higherOffLeastIsolated active mask=some picked →
    let plan := higherOffReplicaPlanFromTable (os:=os) (fun o=>(kind o).val) active shared privateSlot trace
    let r' := r ∘ plan
    picked∈active ∧
    (run r' picked false=run r picked true ∧ run r' picked true=run r picked false) ∧
    (∀ j∈active,j≠picked→∀ b,run r' j b=run r j b) := by
  intro run trace mask hPick plan r'
  obtain ⟨hAct,hDis⟩ := higher_off_least_isolated_spec active mask hPick
  have hPlan : plan=higherOffKeywisePerm
      (fun U=>if U∈mask picked then Equiv.swap shared (privateSlot picked) else Equiv.refl _) := by
    unfold plan higherOffReplicaPlanFromTable
    change (match higherOffLeastIsolated active mask with
      | none => Equiv.refl _
      | some i => higherOffKeywisePerm
          (fun U=>if U∈mask i then Equiv.swap shared (privateSlot i) else Equiv.refl _))=_
    rw [hPick]
  have hall (i : Fin 4) (b : Bool) (o : O) (ho : o∈reads (run r i b).1) :
      (kind o).val∈mask i := by
    have hi : (kind o).val∈higherOffReadTable (fun o=>(kind o).val) trace i b :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨o,ho,rfl⟩)
    cases b
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ hi
  have ha (o) (ho : o∈reads (timed (higherOffSelectedGet kind r shared)
      catalog next fuel (root picked) t).1) := hall picked false o ho
  have hb (o) (ho : o∈reads (timed (higherOffSelectedGet kind r (privateSlot picked))
      catalog next fuel (root picked) t).1) := hall picked true o ho
  refine ⟨hAct,?_,?_⟩
  · simpa [run,r',hPlan] using higher_off_selected_timed_trace_swap kind r shared
      (privateSlot picked) (mask picked) catalog next fuel (root picked) t ha hb
  · intro j hj hne b
    let w := if b then privateSlot j else shared
    have hR (o) (ho : o∈reads (timed (higherOffSelectedGet kind r w)
        catalog next fuel (root j) t).1) :
        (kind o).val∉mask picked ∨ (w≠shared ∧ w≠privateSlot picked) := by
      left
      intro hh
      exact Finset.disjoint_left.mp (hDis j hj hne) hh (hall j b o ho)
    simpa [run,r',hPlan,w] using higher_off_timed_other_job_stable kind r shared
      (privateSlot picked) w (mask picked) catalog next fuel (root j) t hR

theorem higher_off_table_plan_active_support_congr {O C : Type*}
    {os : List Offer} {W : ℕ} (kind : O→Offer)
    (active : Finset (Fin 4)) (shared : Fin W) (privateSlot : Fin 4→Fin W)
    (t t' : Fin 4×Bool→List (Action C O))
    (h : ∀ i∈active, higherOffReadTable kind t i false∪higherOffReadTable kind t i true =
       higherOffReadTable kind t' i false∪higherOffReadTable kind t' i true) :
    higherOffReplicaPlanFromTable (os:=os) kind active shared privateSlot t' =
      higherOffReplicaPlanFromTable (os:=os) kind active shared privateSlot t := by
  let p := fun i=>higherOffReadTable kind t i false∪higherOffReadTable kind t i true
  let p' := fun i=>higherOffReadTable kind t' i false∪higherOffReadTable kind t' i true
  have hPP (i) (hi : i∈active) : p i=p' i := h i hi
  have hIso : higherOffIsolated active p'=higherOffIsolated active p := by
    ext i
    simp only [higherOffIsolated,Finset.mem_filter]
    constructor <;> intro hi
    · refine ⟨hi.1,?_⟩
      intro j hj hn
      rw [hPP i hi.1,hPP j hj]
      exact hi.2 j hj hn
    · refine ⟨hi.1,?_⟩
      intro j hj hn
      rw [←hPP i hi.1,←hPP j hj]
      exact hi.2 j hj hn
  have hLeast : higherOffLeastIsolated active p'=higherOffLeastIsolated active p := by
    unfold higherOffLeastIsolated
    simp [hIso]
  unfold higherOffReplicaPlanFromTable
  change (match higherOffLeastIsolated active p' with
    | none=>Equiv.refl _
    | some i=>higherOffKeywisePerm (fun U=>if U∈p' i then Equiv.swap shared (privateSlot i) else Equiv.refl _)) =
    (match higherOffLeastIsolated active p with
    | none=>Equiv.refl _
    | some i=>higherOffKeywisePerm (fun U=>if U∈p i then Equiv.swap shared (privateSlot i) else Equiv.refl _))
  rw [hLeast]
  cases hR : higherOffLeastIsolated active p with
  | none => rfl
  | some i =>
    have hi := (higher_off_least_isolated_spec active p hR).1
    change higherOffKeywisePerm (fun U=>if U∈p' i then Equiv.swap shared (privateSlot i) else Equiv.refl _) =
      higherOffKeywisePerm (fun U=>if U∈p i then Equiv.swap shared (privateSlot i) else Equiv.refl _)
    rw [←hPP i hi]

#print axioms higher_off_table_plan_active_support_congr
#print axioms higher_off_replay_actual_least_plan
end
end JSP960.TrueFourCycle
