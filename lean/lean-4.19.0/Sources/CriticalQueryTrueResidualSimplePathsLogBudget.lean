module

public import CriticalQueryTrueResidualSimplePathsPriorityTrace
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
open TapeSupport VisitUnique LongBin
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
open CanonicalDefect
variable {R I E V : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address R g os L) := Classical.decEq _

theorem p3_logged_real_reads_count
    [LinearOrder V] [DecidableEq ((OfferType os)⊕(I×Address R g os L))]
    (hw : ∀ a∈os.toFinset,Eligible g a)
    (i : I) (cs : List (Call R g os L)) (hc : ∀ c∈cs,Regular (physicalCall c))
    (fuel J M : ℕ) (hF : ∀ c∈cs,fuel+c.history.back.length≤L+1)
    (hRoots : cs.Pairwise (fun a b=>a.root≠b.root))
    (t : V) (key : Event (Address R g os L)→E) (get : E→V)
    (seen : Finset ((OfferType os)⊕(I×Address R g os L)))
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M) :
    let q := degreeLogEval (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen []
      (p3PriorityPlan fuel t cs)
    (words (q.1.map Prod.fst)).length≤(J+cs.length)*(2*M) := by
  classical
  dsimp only
  let prog := p3PriorityPlan fuel t cs
  let q := degreeLogEval (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen [] prog
  let tr := q.1.map Prod.fst
  let f : Address R g os L→V := fun o=>get (key (Event.read o))
  let plan := cs.map (·,t)
  let hi := fun (T : Offer) (h:T∈os)=>hw T (List.mem_toFinset.mpr h)
  have hF' : ∀ r∈plan,fuel+r.1.history.back.length≤L+1 := by
    intro r hr
    obtain ⟨c,hc',rfl⟩:=List.mem_map.mp hr
    exact hF c hc'
  have hC' : ∀ r∈plan,Regular (physicalCall r.1) := by
    intro r hr
    obtain ⟨c,hc',rfl⟩:=List.mem_map.mp hr
    exact hc c hc'
  have hP' : plan.Pairwise (fun a b=>a.1.root≠b.1.root) := by
    simpa [plan,List.pairwise_map] using hRoots
  have hPre := degree_log_events_prefix (degreePhysicalToken i) key (degreePhysicalCapReject J) get seen [] prog
  have hPref : tr <+: p3PriorityTrace plan fuel f := by
    unfold prog at hPre
    rw [p3_priority_plan_trace_eq] at hPre
    exact hPre
  have hn := hPref.sublist.nodup (p3_priority_trace_nodup plan fuel f hF' hP')
  have hLegal := p3_priority_trace_legal plan fuel f hi hC'
  have hSupport := p3_priority_trace_support plan fuel f hi hC' hF'
  have hj : tr.countP degreeEntryBit≤J := by
    simpa only [List.countP_nil,add_zero,tr,q] using
      degree_logged_enter_count (degreePhysicalToken i) key get seen [] J prog (by simp)
  let ent := (tr.filterMap (fun e=>match e with | .read _=>none | .enter o=>some o)).toFinset
  let rows := cs.toFinset∪(ent.image nextCall)
  have hEnt : ent.card≤tr.countP degreeEntryBit := by
    refine (List.toFinset_card_le _).trans_eq ?_
    rw [List.length_filterMap_eq_countP]
    apply congrArg (fun b : Event (Address R g os L)→Bool=>tr.countP b)
    funext e
    cases e <;> rfl
  have hRow : rows.card≤J+cs.length := by
    exact (card_union_le _ _).trans ((Nat.add_le_add (List.toFinset_card_le _) (card_image_le.trans
      (hEnt.trans hj))).trans_eq (Nat.add_comm _ _))
  have hCap (r) (hr : r∈rows) : (catalog r).toFinset.card≤2*M := by
    apply candidate_count hw r _ M hM
    rcases mem_union.mp hr with hr|hr
    · exact hc r (List.mem_toFinset.mp hr)
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hr
      obtain ⟨e,he,heq⟩:=List.mem_filterMap.mp (List.mem_toFinset.mp hp)
      cases e with
      | read x => cases heq
      | enter x =>
        have hpx : x=p := Option.some.inj heq
        subst x
        have hleg := hLegal (.enter p) (hPref.sublist.subset he)
        exact next_regular hi hleg.2 hleg.1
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
      have hh : p3PriorityTrace plan fuel f=pre++Event.read o::(suf++post) := by
        rw [←hp',hS,List.append_assoc]
        rfl
      have hO := hLegal (.read o) ((hh ▸ (by simp)) : Event.read o∈p3PriorityTrace plan fuel f)
      refine mem_biUnion.mpr ⟨o.1,?_,List.mem_toFinset.mpr hO.1⟩
      rcases hSupport _ _ _ hh with ⟨s,hs⟩|⟨p,hp,hNext⟩
      · obtain ⟨c,hc',he⟩:=List.mem_map.mp hs
        exact mem_union_left _ (List.mem_toFinset.mpr ((congrArg Prod.fst he) ▸ hc'))
      · apply mem_union_right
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

end
end JSP960.TerminalDegreeAdaptive.ManySpines

