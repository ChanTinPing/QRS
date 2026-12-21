module

public import TrueFourCycleForwardActualPivotPrune
public import TrueFourCycleForwardInvokeTransport
public import TrueFourCycleForwardNamedSlots
@[expose] public section

/-! Exact handoff from two accepting raw-clock worlds to the
pivot-removed common physical tape in the zero-extra case. The full
forward birth ledger, not just the pair decisions, survives transport. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def avoidPivotKey {m : ℕ} {os : List Offer} (pivot : Offer)
    (key : Fin m ↪ OfferType os) (hAway : ∀ i,(key i).val≠pivot) :
    Fin m ↪ OfferType (trimOffers os {pivot}) where
  toFun i := ⟨(key i).val,List.mem_toFinset.mpr
    ((mem_trim_iff os {pivot} _).mpr ⟨List.mem_toFinset.mp (key i).property,
      by simpa only [Finset.mem_singleton] using hAway i⟩)⟩
  inj' := fun a b h => key.injective (Subtype.ext (congrArg (fun T : OfferType (trimOffers os {pivot}) => T.val) h))

def mixedForwardNamedJob {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (key : Fin m ↪ OfferType os) (caller : Fin m → Call Root g os B)
    (get : Fin m → Address Root g os B→ℝ) (i : Fin m) :
    ForwardPaidJob (Address Root g os B) (Call Root g os B) :=
  ⟨caller i,(caller i,key i),get i⟩

set_option maxHeartbeats 1200000 in
theorem true_clean_forward_pivot_transport
    {Root : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (hAway : ∀ i,(key i).val≠pivot)
    (caller : Fin m → Call Root g os B)
    (hNoParent : ∀ i,(physicalCall (caller i)).parent=none)
    (get : Fin m → Address Root g os B → ℝ)
    (x : OfferType os→ℝ) (hX : Function.Injective x)
    (hSame : ∀ i o,o.2.val≠pivot → get i o=x o.2)
    (hInject : ∀ i c a,a∈catalog c → ∀ b∈catalog c,get i a=get i b → a=b)
    (hTime : StrictMono (fun i => x (key i)))
    (k : ℕ) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges pivot⊆within seen g.toFinset)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈faceEdges pivot ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val) :
    let P := actualPresentation Root g os B hinit
    let ban : Finset Offer := {pivot}
    let sub := trimOffers os ban
    let Q := actualPresentation Unit g sub B
      (fun T h => hinit T ((mem_trim_iff os ban T).mp h).1)
    let seed := faceEdges pivot
    let J := mixedForwardNamedJob key caller get
    let key' := avoidPivotKey pivot key hAway
    let d := fun i : Fin m => rootCall (g:=g) (os:=sub) (L:=B) () (caller i).focus
    let x' := fun T : OfferType sub => x (thinType ban T)
    let new := forwardNamedJob key' d x'
    extraSnapshot P seed seen (forwardPaidCompilation P k (List.ofFn J))=∅ →
    timelineVisits P (forwardPaidCompilation P k (List.ofFn J)) =
      timelineVisits Q (forwardPaidCompilation Q k (List.ofFn new)) ∧
    extraSnapshot Q seed seen (forwardPaidCompilation Q k (List.ofFn new))=∅ ∧
    ∀ i,(timed (get i) catalog nextCall k (nextCall (caller i,key i)) (x (key i))).2 =
      (timed (fun a : Address Unit g sub B => x' a.2) catalog nextCall k
        (nextCall (d i,key' i)) (x' (key' i))).2 := by
  classical
  intro P ban sub Q seed J key' d x' new h0
  let jobs := List.ofFn J
  let cast : Fin jobs.length ≃ Fin m := finCongr List.length_ofFn
  have hJob (i : Fin jobs.length) : jobs.get i=J (cast i) := List.get_ofFn J i
  have hMarkClock (i : Fin m) : get i (caller i,key i)=x (key i) := hSame _ _ (hAway i)
  have hTyped (i : Fin m) : thinType ban (key' i)=key i := Subtype.ext rfl
  have hX' (i : Fin m) : x' (key' i)=x (key i) := congrArg x (hTyped i)
  have hNewCat (i : Fin m) : (d i,key' i)∈catalog (d i) := by
    apply catalog_mem.mpr
    have h := (catalog_mem.mp (hCat i)).2
    refine ⟨rfl,?_⟩
    have hF : (physicalCall (d i)).focus=(physicalCall (caller i)).focus := rfl
    have hP : (physicalCall (d i)).parent=none := rfl
    rw [hF,hP,←hNoParent i]
    exact h
  have hCommon : ∀ A∈jobs,∀ U∈jobs,∀ o,P.kind o=P.kind U.offer → A.get o=U.get U.offer := by
    intro A hA U hU o hE
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hU
    change o.2.val=(key j).val at hE
    change get i o=get j (caller j,key j)
    rw [hSame i o (hE.symm ▸ hAway j),hMarkClock j,Subtype.ext hE]
  have hChron : jobs.Pairwise (fun A U => A.get A.offer < U.get U.offer) := by
    rw [List.pairwise_iff_get]
    intro i j h
    rw [hJob,hJob]
    change get (cast i) (caller (cast i),key (cast i)) < get (cast j) (caller (cast j),key (cast j))
    rw [hMarkClock,hMarkClock]
    exact hTime h
  have hReady := forward_jobs_ready_from_earlier_face_support P seen seed
    (fun e he => (Finset.mem_filter.mp (hSeed he)).2) jobs
    (fun i => by rw [hJob]; exact hCat (cast i))
    (by
      intro i e he
      rw [hJob] at he
      rcases hPrev (cast i) e he with hs|⟨j,hj,he⟩
      · exact Or.inl hs
      · refine Or.inr ⟨cast.symm j,hj,?_⟩
        rw [hJob,Equiv.apply_symm_apply]
        exact he)
  have hDisabled : ∀ T∈os,enabled seed T=false → faceEdges T⊆seed := by
    intro T _ h
    have hEq := (single_pivot_seed_disables_only_itself pivot T).mp h
    simp [hEq,seed]
  have hActive : ∀ A∈jobs,enabled seed (P.kind A.offer)=true := by
    intro A hA
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    change enabled seed (key i).val=true
    cases h : enabled seed (key i).val with
    | true => rfl
    | false => exact (hAway i ((single_pivot_seed_disables_only_itself pivot (key i).val).mp h)).elim
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hNoRead := forward_completed_jobs_avoid_disabled_reads P k jobs hHost hCanon seen seed hSeed
    hReady hActive hDisabled hChron hCommon h0
  have hAssay (i : Fin m) :
      let A := timed (get i) catalog nextCall k (nextCall (caller i,key i)) (x (key i))
      let B := timed (fun a : Address Unit g sub B => x' a.2) catalog nextCall k
        (nextCall (d i,key' i)) (x' (key' i))
      timelineVisits P A.1=timelineVisits Q B.1 ∧ A.2=B.2 := by
    have hMatch0 : TrimMatch ban (caller i) (d i) :=
      ⟨rfl,fun T _ => by rw [hNoParent i]; rfl⟩
    have hOld : (caller i,key i)∈trimCatalog ban (caller i) :=
      List.mem_filter.mpr ⟨hCat i,by simpa [ban] using hAway i⟩
    have hMatch := reduced_next_matches ban hinit (caller i) (d i) hMatch0
      (caller i,key i) (d i,key' i) hOld (hNewCat i) (hTyped i).symm
    have hGate := timed_drop_unread_gates_then_replace_their_values
      (get i) (fun a : Address Root g os B => x a.2) catalog nextCall
      (fun _ o => decide (o.2.val∉ban)) (hInject i)
      (fun c o _ h => hSame i o (by simpa [ban] using of_decide_eq_true h))
      k (nextCall (caller i,key i)) (x (key i))
      (fun c o ho => by
        have hR := hNoRead (J i) (List.mem_ofFn.mpr ⟨i,rfl⟩) c o (by
          change Action.read c o∈(timed (get i) catalog nextCall k
            (nextCall (caller i,key i)) (get i (caller i,key i))).1
          rwa [hMarkClock])
        apply decide_eq_true
        intro hBad
        have hEq := Finset.mem_singleton.mp hBad
        have hf := (single_pivot_seed_disables_only_itself pivot o.2.val).mpr hEq
        change enabled (faceEdges pivot) o.2.val=true at hR
        rw [hf] at hR
        exact Bool.false_ne_true hR)
    have hTransport := timed_trim_birth_ledger ban hinit x hX (nextCall (caller i,key i))
      (nextCall (d i,key' i)) hMatch k (x (key i))
    change (timed (fun a : Address Root g os B => x a.2) (trimCatalog ban)
      nextCall k (nextCall (caller i,key i)) (x (key i))) = _ at hGate
    dsimp only at hTransport ⊢
    rw [hX']
    rw [hGate] at hTransport
    exact hTransport
  have hVisit (i : Fin m) :
      timelineVisits P (forwardPaidBlock P k (J i)) =
        timelineVisits Q (forwardPaidBlock Q k (new i)) := by
    have hSameVisit := visit_eq_of_same_focus_and_kind P Q (caller i) (d i)
      (caller i,key i) (d i,key' i) rfl rfl
    have h1 := (hAssay i).1
    have h2 : (new i).get (new i).offer=x (key i) :=
      (forwardNamedPrio_on_type x' (key' i)).trans (hX' i)
    have hGet (a : Address Unit g sub B) : (new i).get a=x' a.2 :=
      forwardNamedPrio_on_type x' a.2
    have ht : (new i).get=(fun a => x' a.2) := funext hGet
    simp only [forwardPaidBlock,timelineVisits,invocations_read,invocations_invoke,List.map_cons]
    refine congrArg₂ List.cons hSameVisit ?_
    change timelineVisits P (timed (get i) catalog nextCall k (nextCall (caller i,key i))
      (get i (caller i,key i))).1 = timelineVisits Q (timed (new i).get catalog nextCall k
        (nextCall (d i,key' i)) ((new i).get (new i).offer)).1
    rw [hMarkClock,h2,ht]
    simpa only [hX'] using h1
  have hAll (ls : List (Fin m)) :
      timelineVisits P (forwardPaidCompilation P k (ls.map J)) =
        timelineVisits Q (forwardPaidCompilation Q k (ls.map new)) := by
    induction ls with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.map_cons,forwardPaidCompilation,List.flatMap_cons,timelineVisits_append]
      exact congrArg₂ List.append (hVisit i) ih
  have hAllLedger : timelineVisits P (forwardPaidCompilation P k (List.ofFn J)) =
      timelineVisits Q (forwardPaidCompilation Q k (List.ofFn new)) := by
    simpa only [List.ofFn_eq_map] using hAll (List.finRange m)
  exact ⟨hAllLedger,(equal_birth_ledger_exact_extra_snapshot P Q _ _ seed seen hAllLedger).symm.trans h0,
    fun i => (hAssay i).2⟩

end
end JSP960.TrueFourCycle
