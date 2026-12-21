module

public import CriticalQueryTrueResidualSimplePathsManySpines
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological RegisteredSupport SeedOrigin CanonicalDefect
open SeedAndAncestors ScaffoldClosure PriorCompetition VisitUnique DefectPaths TapeSupport
open scoped List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

variable (plan : List (Call Root g os L × ℝ)) (fuel : ℕ) (get : Address Root g os L→ℝ)

theorem trials_trace_nodup
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1)
    (hRoots : plan.Pairwise (fun a b=>a.1.root≠b.1.root)) :
    (trialsTrace plan fuel get).Nodup := by
  unfold trialsTrace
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

theorem trials_trace_legal (hinit : ∀ T∈os,Eligible g T)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1)) :
    ∀ e∈trialsTrace plan fuel get,Legal e.address := by
  intro e he
  obtain ⟨q,hq,he⟩:=List.mem_flatMap.mp he
  exact event_catalog_regular hinit q.1 (hReg q hq) fuel q.2 get e he

theorem trials_trace_support (hinit : ∀ T∈os,Eligible g T)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1))
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1) :
    RawSupport (fun c=>∃ t,(c,t)∈plan) (trialsTrace plan fuel get) := by
  intro pre e post h
  induction plan generalizing pre post with
  | nil => simp [trialsTrace] at h
  | cons row rest ih =>
    rw [trialsTrace,List.flatMap_cons] at h
    have hCap' := fun q hq=>hCap q (List.mem_cons_of_mem row hq)
    have hReg' := fun q hq=>hReg q (List.mem_cons_of_mem row hq)
    have right (P Q : List (Event (Address Root g os L))) (he : trialsTrace rest fuel get=P++e::Q)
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
        simpa [trialsTrace] using hPost.symm
      | cons d ds =>
        simp only [List.cons_append,List.cons.injEq] at hPost
        obtain ⟨rfl,_⟩ := hPost
        rcases (single_replay_admits_actual_prefix hinit row.1 (hReg row List.mem_cons_self)
          fuel row.2 get (hCap row List.mem_cons_self) hRow).2 with hRoot|hParents
        · left
          exact ⟨row.2,by rw [hRoot]; exact List.mem_cons_self⟩
        · exact Or.inr hParents

theorem trial_repeated_read_actual_scaffold
    (hinit : ∀ T∈os,Eligible g T)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1))
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1)
    (hRoots : plan.Pairwise (fun a b=>a.1.root≠b.1.root))
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (seed : Finset Edge) (known : Finset ℕ)
    (hCanon : ∀ e∈seed,e.1<e.2) (hKnown : ∀ e∈seed,e.1∈known ∧ e.2∈known)
    (hSeed : seed⊆g.toFinset) (hTF : ∀ t : Offer,¬faceEdges t⊆seed)
    (hNoExtra : ∀ x∈known,∀ y∈known,x≠y → edge x y∈g.toFinset → edge x y∈seed)
    (owner : Edge→Call Root g os L)
    (hOwn : ∀ q∈plan,∀ e∈(physicalCall q.1).focus,e∈seed ∧ owner e=q.1)
    (hInside : ∀ q∈plan,focusInside q.1 known)
    (hRepeat : ¬NoConflict (fun o : Address Root g os L=>o.2.1) (words (trialsTrace plan fuel get))) :
    ∃ P Q : TrialSpine plan fuel get,
      let j := (P.addresses++Q.addresses).toFinset.card
      ∃ V : Finset Nat,∃ E : Finset Edge,
        V.card≤known.card+j ∧ seed⊆E ∧ E⊆g.toFinset ∧ E.card=seed.card+2*j+1 ∧
        ∀ e∈E,e.1∈V ∧ e.2∈V := by
  let roots := fun c=>∃ t,(c,t)∈plan
  have hn := trials_trace_nodup plan fuel get hCap hRoots
  rcases canonical_supported_tracked_defect hinit roots (trialsTrace plan fuel get)
    (trials_trace_legal plan fuel get hinit hReg) (trials_trace_support plan fuel get hinit hReg hCap)
    hn seed known hCanon hKnown hSeed hTF owner
    (by rintro c ⟨t,ht⟩; exact hOwn (c,t) ht) with h|⟨x,hx,y,hy,hxy,hE,hnE⟩|⟨pre,o,post,hSplit,G,hG⟩
  · exact (hRepeat h).elim
  · exact (hnE (hNoExtra x hx y hy hxy hE)).elim
  · obtain ⟨P,Q,_,hResult⟩:=trial_actual_closed_spines hinit roots row hrow pre post o
      hSplit hn G seed known hG hKnown hInside
    exact ⟨P,Q,hResult⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

