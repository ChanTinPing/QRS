module

public import TerminalDegreePrivatePriorityOrder
public import TerminalDegreeFiniteRecordAlphabet
public import TerminalDegreeHistoricalRoster
@[expose] public section

/-! Each real past record has at most J+1 exposed rows, including the
initial root row. Eager losing candidates remain in this count; the
last interrupted row costs no more than a complete row. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
open TapeSupport VisitUnique LongBin
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O V K E B : Type*} [DecidableEq K]

theorem degree_log_events_prefix
    (physical : O→K) (key : O→E) (reject : List (O×V)→O→Bool) (get : E→V)
    (S : Finset K) (h : List (O×V)) (p : Program O V B) :
    ((degreeLogEval physical key reject get S h p).1.map Prod.fst) <+:
      (p.run (get∘key)).1 := by
  induction p generalizing S h with
  | stop t => exact ⟨[],rfl⟩
  | ask o f ih =>
    by_cases hP : physical o∈S ∨ reject h o=true
    · simp [degreeLogEval,hP]
    · obtain ⟨q,hq⟩:=ih (get (key o)) (insert (physical o) S) ((o,get (key o))::h)
      refine ⟨q,?_⟩
      simp only [degreeLogEval,ite_eq_right hP,List.map_cons,List.cons_append,Program.run,Function.comp_apply]
      exact congrArg (List.cons o) hq

theorem degree_logged_enter_count
    (physical : Event O→K) (key : Event O→E) (get : E→V)
    (S : Finset K) (h : List (Event O×V)) (J : ℕ) (p : Program (Event O) V B)
    (hJ : h.countP (degreeEntryBit ∘ Prod.fst)≤J) :
    ((degreeLogEval physical key (degreePhysicalCapReject J) get S h p).1.map Prod.fst).countP degreeEntryBit
      +h.countP (degreeEntryBit ∘ Prod.fst)≤J := by
  induction p generalizing S h with
  | stop b => simpa [degreeLogEval] using hJ
  | ask o f ih =>
    by_cases hP : physical o∈S ∨ degreePhysicalCapReject J h o=true
    · simpa [degreeLogEval,hP] using hJ
    · have hNew : ((o,get (key o))::h).countP (degreeEntryBit ∘ Prod.fst)≤J := by
        cases o with
        | read x => simpa [List.countP_cons,degreeEntryBit,Function.comp_def] using hJ
        | enter x =>
          have hi : ¬J≤h.countP (degreeEntryBit ∘ Prod.fst) := fun h=>hP (Or.inr (by simp [degreePhysicalCapReject,h]))
          simp only [List.countP_cons,Function.comp_apply,degreeEntryBit,ite_true]
          omega
      have hh := ih (get (key o)) (insert (physical o) S) ((o,get (key o))::h) hNew
      simp only [degreeLogEval,ite_eq_right hP,List.map_cons,List.countP_cons,Function.comp_apply] at hh ⊢
      split at hh <;> split <;> simp_all
      omega

theorem degree_read_words_nodup (tr : List (Event O)) (h : tr.Nodup) : (words tr).Nodup := by
  induction tr with
  | nil => simp
  | cons e xs ih =>
    have hn := List.nodup_cons.mp h
    cases e with
    | enter o => simpa only [words_enter_cons] using ih hn.2
    | read o =>
      rw [words_read_cons]
      exact List.nodup_cons.mpr ⟨fun ho=>hn.1 (List.mem_filterMap.mp ho |>.elim (by
        intro e he
        cases e with
        | read w => exact (Option.some.inj he.2) ▸ he.1
        | enter w => cases he.2)),ih hn.2⟩

variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _

theorem degree_logged_real_reads_count
    [LinearOrder V] [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (i : I) (c : Call Unit g os L) (hc : Regular (physicalCall c))
    (fuel J M : ℕ) (hF : fuel+c.history.back.length≤L+1)
    (t : V) (key : Event (Address Unit g os L)→E) (get : E→V)
    (seen : Finset ((OfferType os)⊕(I×Address Unit g os L)))
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M) :
    let q := degreeLogEval (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen []
      (degreePriorityScout c fuel t)
    (words (q.1.map Prod.fst)).length≤(J+1)*(2*M) := by
  classical
  dsimp only
  let prog := degreePriorityScout c fuel t
  let q := degreeLogEval (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen [] prog
  let tr := q.1.map Prod.fst
  let f : Address Unit g os L→V := fun o=>get (key (Event.read o))
  have hPre := degree_log_events_prefix (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen [] prog
  have hPref : tr <+: (canonicalVisits c fuel t f).1 := by
    change tr <+: (prog.run (get ∘ key)).1 at hPre
    unfold prog degreePriorityScout at hPre
    rw [degree_instrumented_scanner_run] at hPre
    exact hPre
  have hn := hPref.sublist.nodup (canonicalVisits_nodup c fuel t f hF)
  have hj : tr.countP degreeEntryBit≤J := by
    simpa only [List.countP_nil,add_zero,tr,q] using
      degree_logged_enter_count (degreePhysicalToken i) key get seen [] J prog (by simp)
  let ent := (tr.filterMap (fun e=>match e with | .read _=>none | .enter o=>some o)).toFinset
  let rows := insert c (ent.image nextCall)
  have hEnt : ent.card≤tr.countP degreeEntryBit := by
    refine (List.toFinset_card_le _).trans_eq ?_
    rw [List.length_filterMap_eq_countP]
    apply congrArg (fun b : Event (Address Unit g os L)→Bool=>tr.countP b)
    funext e
    cases e <;> rfl
  have hRow : rows.card≤J+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (hEnt.trans hj)) _)
  have hCap (r) (hr : r∈rows) : (catalog r).toFinset.card≤2*M := by
    apply candidate_count hw r _ M hM
    rcases mem_insert.mp hr with rfl|hr
    · exact hc
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hr
      obtain ⟨e,he,heq⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp hp)
      cases e with
      | read x => cases heq
      | enter x =>
        have hpx : x=p := Option.some.inj heq
        subst x
        have hleg := event_catalog_regular (fun T h=>hw T (List.mem_toFinset.mpr h)) c hc fuel t f
          (.enter p) (hPref.sublist.subset he)
        exact next_regular (fun T h=>hw T (List.mem_toFinset.mpr h)) hleg.2 hleg.1
  have hR : (words tr).toFinset⊆rows.biUnion (fun r=>(catalog r).toFinset) := by
    intro o ho
    obtain ⟨e,he,heq⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp ho)
    cases e with
    | enter a => cases heq
    | read a =>
      have hA : a=o := Option.some.inj heq
      subst a
      obtain ⟨pre,suf,hS⟩:=List.append_of_mem he
      obtain ⟨post,hp'⟩:=hPref
      have hh : (canonicalVisits c fuel t f).1=pre++Event.read o::(suf++post) := by
        rw [←hp',hS,List.append_assoc]
        rfl
      have hO := single_replay_admits_actual_prefix (fun T h=>hw T (List.mem_toFinset.mpr h)) c hc fuel t f hF hh
      refine mem_biUnion.mpr ⟨o.1,?_,List.mem_toFinset.mpr hO.1.1⟩
      rcases hO.2 with hh|⟨p,hp,hNext⟩
      · exact mem_insert.mpr (Or.inl hh)
      · apply mem_insert_of_mem
        refine mem_image.mpr ⟨p,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨.enter p,?_ ,rfl⟩),hNext⟩
        rw [hS]
        exact List.mem_append_left _ hp
  calc
    (words tr).length = (words tr).toFinset.card := (List.toFinset_card_of_nodup (degree_read_words_nodup tr hn)).symm
    _≤(rows.biUnion (fun r=>(catalog r).toFinset)).card := card_le_card hR
    _≤∑ r∈rows,(catalog r).toFinset.card := card_biUnion_le
    _≤∑ _∈rows,2*M := sum_le_sum hCap
    _≤_ := by
      simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hRow

#print axioms degree_logged_real_reads_count
end
end JSP960.TerminalDegreeAdaptive
