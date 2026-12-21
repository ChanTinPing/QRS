module

public import CriticalQueryTrueResidualSimplePathsOldRead
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Set TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Chronological CanonicalDefect SeedOrigin
open SeedAndAncestors ScaffoldClosure PriorCompetition PathLayout RegisteredSupport LongBin
open scoped Classical List
noncomputable section
universe u
variable {R I : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem p3_clean_raw_tokens_nodup
    (i : I) (hi : ∀ T∈os,Eligible g T) (roots : Call R g os L→Prop)
    (tr : List (Event (Op R g os L))) (hN : (tr.map CanonicalDefect.erase).Nodup)
    (S : Snapshot (spec hi roots) tr.reverse) :
    ((tr.map CanonicalDefect.erase).map (degreePhysicalToken i)).Nodup := by
  classical
  have hC := degree_clean_snapshot_no_conflict (spec hi roots) tr S
  apply List.Nodup.map_on _ hN
  intro e he f hf heq
  obtain ⟨e',he',rfl⟩:=List.mem_map.mp he
  obtain ⟨f',hf',rfl⟩:=List.mem_map.mp hf
  cases e' with
  | read o =>
    cases f' with
    | read p =>
      have ho : o∈words tr := words_of_read he'
      have hp : p∈words tr := words_of_read hf'
      have he : o.1.2=p.1.2 := Sum.inl.inj heq
      have hKind : (spec hi roots).kind o=(spec hi roots).kind p := congrArg Subtype.val he
      rw [hC o ho p hp hKind]
    | enter p => exact (Sum.noConfusion heq)
  | enter o =>
    cases f' with
    | read p => exact (Sum.noConfusion heq)
    | enter p =>
      have hEq : (i,o.1)=(i,p.1) := Sum.inr.inj heq
      exact congrArg Event.enter (congrArg Prod.snd hEq)


theorem p3_plan_row_trace_sublist (plan : List (Call R g os L×ℝ)) (fuel : ℕ)
    (get : Address R g os L→ℝ) (c : Call R g os L) (t : ℝ) (hc : (c,t)∈plan) :
    (canonicalVisits c fuel t get).1<+trialsTrace plan fuel get := by
  obtain ⟨a,b,he⟩:=List.append_of_mem hc
  rw [he,trialsTrace,List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- A rejected joint private query is paid by a true global first extra,
an old-label entered ancestry (possibly found via a losing eager read),
or an excess of actually entered nodes. Old starting seeds are handled
separately by the exact P3 seed roster bound. -/
theorem p3_private_abort_cover
    [DecidableEq ((OfferType os)⊕(I×Address R g os L))]
    (i : I) (hi : ∀ T∈os,Eligible g T)
    (plan : List (Call R g os L×ℝ)) (fuel J : ℕ)
    (hReg : ∀ q∈plan,Regular (physicalCall q.1))
    (hCap : ∀ q∈plan,fuel+q.1.history.back.length≤L+1)
    (hRoots : plan.Pairwise (fun a b=>a.1.root≠b.1.root))
    (hTime : ∀ q∈plan,q.2=1)
    (seed : Finset Edge) (known : Finset ℕ)
    (hCanon : ∀ e∈seed,e.1<e.2) (hKnown : ∀ e∈seed,e.1∈known ∧ e.2∈known)
    (hSeed : seed⊆g.toFinset) (hTF : ∀ t : Offer,¬faceEdges t⊆seed)
    (hNoExtra : ∀ x∈known,∀ y∈known,x≠y → edge x y∈g.toFinset → edge x y∈seed)
    (owner : Edge→Call R g os L)
    (hOwn : ∀ q∈plan,∀ e∈(physicalCall q.1).focus,e∈seed ∧ owner e=q.1)
    (hCoverage : ∀ x∈known,∃ e∈seed,x=e.1 ∨ x=e.2)
    (S : Finset ((OfferType os)⊕(I×Address R g os L))) (H : Finset ℕ)
    (hAway : ∀ q∈plan,DegreeFocusAway q.1 H)
    (hDummy : ∀ o,Sum.inr (i,o)∉S)
    (hSeen : ∀ T : OfferType os,Sum.inl T∈S→faceVerts T.val⊆H)
    (z : Event (Address R g os L)→ℝ) (hBox : ∀ o,z (Event.read o)∈Icc (0:ℝ) 1)
    (hAbort : degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J)
      z S [] (p3InstrumentedPlan fuel plan)=none) :
    let get := fun o=>z (Event.read o)
    J<(trialsTrace plan fuel get).countP degreeEntryBit ∨
      get∈p3ActualAnchoredExtra hi (fun c=>∃ t,(c,t)∈plan) plan fuel seed known ∨
      ∃ row∈plan,∃ w∈H,get∈p3ActualOldMarkEvent row.1 known fuel J w := by
  classical
  dsimp only
  let get := fun o=>z (Event.read o)
  let tr := trialsTrace plan fuel get
  let roots := fun c=>∃ t,(c,t)∈plan
  by_cases hJ : J<tr.countP degreeEntryBit
  · exact Or.inl hJ
  · right
    have hN := trials_trace_nodup plan fuel get hCap hRoots
    rcases p3_plan_clean_or_extra hi plan fuel get hReg hCap hRoots seed known hCanon hKnown hSeed hTF
      hNoExtra owner hOwn with ⟨C,hO⟩|⟨pre,post,q,hSplit,G,hO⟩
    · right
      let leg := trials_trace_legal plan fuel get hi hReg
      have hc : (tr.map (degreePhysicalToken i)).Nodup := by
        have hNL : ((lift tr leg).map CanonicalDefect.erase).Nodup := by
          rw [erase_lift]
          exact hN
        simpa only [erase_lift] using p3_clean_raw_tokens_nodup i hi roots (lift tr leg) hNL C
      have hAll := degree_censored_cap_abort_cover (degreePhysicalToken i) id z S J
        (p3InstrumentedPlan fuel plan) hAbort
      rw [Function.comp_id,p3_instrumented_plan_trace] at hAll
      obtain ⟨a,ha,hOld⟩ := (hAll.resolve_left (not_not.mpr hc)).resolve_right hJ
      cases a with
      | enter o => exact (hDummy o hOld).elim
      | read o =>
        obtain ⟨row,hr,ha⟩:=List.mem_flatMap.mp ha
        obtain ⟨c,t⟩:=row
        have hT : t=1 := hTime _ hr
        subst t
        have hSub := p3_plan_row_trace_sublist plan fuel get c 1 hr
        have hEntryCap := (List.Sublist.countP_le (p:=degreeEntryBit) hSub).trans (Nat.le_of_not_gt hJ)
        have hRank := origin_full_seed_keeps_rank_zero C.state seed known hO hCoverage
        obtain ⟨w,p,born,hW,_,hDep,_,_,hP,hBorn,hFresh,hLast⟩:=p3_clean_old_read_true_path
          hi plan c fuel J 1 hr get leg C (hSub.nodup hN) hEntryCap (hReg _ hr) known H
          (fun v hv=>(hRank v hv).2) (hAway _ hr) o ha (hSeen o.2 hOld)
        refine ⟨(c,1),hr,w,hW,hBox,p.length,hDep,p,?_,hP⟩
        exact (degree_old_word_roster_spec ..).mpr
          ⟨actual_route get fuel c 1 p hP,get,born,hP,hBorn,hFresh,hLast⟩
    · exact Or.inl ⟨hBox,pre,post,q,hSplit,G,hO,origin_full_seed_keeps_rank_zero G.before.state
        seed known hO hCoverage⟩

end
end JSP960.TerminalDegreeAdaptive.ManySpines

#print axioms JSP960.TerminalDegreeAdaptive.ManySpines.p3_private_abort_cover
