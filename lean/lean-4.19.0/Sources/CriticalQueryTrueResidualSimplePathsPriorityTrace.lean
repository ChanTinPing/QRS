module

public import CriticalQueryTrueResidualSimplePathsJointAbort
public import TerminalDegreeCensoredReadBudget
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookPrivateCavity BookSingleSurvival Catalog Visits PriorCompetition Eager ScaffoldClosure
open SeedAndAncestors TapeSupport VisitUnique LongBin RegisteredSupport CanonicalDefect
open scoped Classical List
noncomputable section
universe u
variable {R : Type u} {V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _

def p3PriorityTrace (plan : List (Call R g os L×V)) (fuel : ℕ) (get : Address R g os L→V) :=
  plan.flatMap (fun row=>(canonicalVisits row.1 fuel row.2 get).1)

theorem p3_priority_plan_trace_eq (cs : List (Call R g os L)) (fuel : ℕ) (t : V)
    (z : Event (Address R g os L)→V) :
    ((p3PriorityPlan fuel t cs).run z).1=p3PriorityTrace (cs.map (·,t)) fuel (fun a=>z (.read a)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [p3PriorityPlan,run_bind,Program.run,List.append_nil,p3PriorityTrace,
      List.map_cons,List.flatMap_cons]
    rw [degree_instrumented_scanner_run]
    change (canonicalVisits c fuel t (fun o=>z (.read o))).1++_ = _
    exact congrArg ((canonicalVisits c fuel t (fun o=>z (.read o))).1 ++ ·) ih

variable (plan : List (Call R g os L×V)) (fuel : ℕ) (get : Address R g os L→V)
theorem p3_priority_trace_nodup
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1)
    (hRoots : plan.Pairwise (fun a b=>a.1.root≠b.1.root)) :
    (p3PriorityTrace plan fuel get).Nodup := by
  unfold p3PriorityTrace
  induction plan with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨hDis,hPairs⟩:=List.pairwise_cons.mp hRoots
    rw [List.flatMap_cons]
    apply (canonicalVisits_nodup row.1 fuel row.2 get (hCap row (List.mem_cons_self))).append
      (ih (fun q hq=>hCap q (List.mem_cons_of_mem _ hq)) hPairs)
    intro e hA hB
    obtain ⟨q,hq,he⟩:=List.mem_flatMap.mp hB
    exact hDis q hq ((event_root row.1 fuel row.2 get e hA).symm.trans
      (event_root q.1 fuel q.2 get e he))

theorem p3_priority_trace_legal (hinit : ∀ T∈os,Eligible g T)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1)) :
    ∀ e∈p3PriorityTrace plan fuel get,Legal e.address := by
  intro e he
  obtain ⟨q,hq,he⟩:=List.mem_flatMap.mp he
  exact event_catalog_regular hinit q.1 (hReg q hq) fuel q.2 get e he

theorem p3_priority_trace_support (hinit : ∀ T∈os,Eligible g T)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1))
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1) :
    RawSupport (fun c=>∃ t,(c,t)∈plan) (p3PriorityTrace plan fuel get) := by
  intro pre e post h
  induction plan generalizing pre post with
  | nil => simp [p3PriorityTrace] at h
  | cons row rest ih =>
    rw [p3PriorityTrace,List.flatMap_cons] at h
    have hCap' := fun q hq=>hCap q (List.mem_cons_of_mem row hq)
    have hReg' := fun q hq=>hReg q (List.mem_cons_of_mem row hq)
    have right (P Q : List (Event (Address R g os L))) (he : p3PriorityTrace rest fuel get=P++e::Q)
        (hp : P⊆pre) :
        (∃ t,(e.address.1,t)∈row::rest) ∨ ∃ p,.enter p∈pre ∧ nextCall p=e.address.1 := by
      rcases ih hReg' hCap' P Q he with ⟨t,ht⟩|⟨p,hp₀,hEq⟩
      · exact Or.inl ⟨t,List.mem_cons_of_mem _ ht⟩
      · exact Or.inr ⟨p,hp hp₀,hEq⟩
    rcases List.append_eq_append_iff.mp h with ⟨s,hPre,hTail⟩|⟨s,hRow,hPost⟩
    · exact right s post hTail (fun q hq=>by rw [hPre]; exact List.mem_append_right _ hq)
    · cases s with
      | nil =>
        apply right [] post _ (by simp)
        simpa [p3PriorityTrace] using hPost.symm
      | cons d ds =>
        simp only [List.cons_append,List.cons.injEq] at hPost
        obtain ⟨rfl,_⟩ := hPost
        rcases (single_replay_admits_actual_prefix hinit row.1 (hReg row List.mem_cons_self)
          fuel row.2 get (hCap row List.mem_cons_self) hRow).2 with hRoot|hParents
        · left
          exact ⟨row.2,by rw [hRoot]; exact List.mem_cons_self⟩
        · exact Or.inr hParents


end
end JSP960.TerminalDegreeAdaptive.ManySpines

