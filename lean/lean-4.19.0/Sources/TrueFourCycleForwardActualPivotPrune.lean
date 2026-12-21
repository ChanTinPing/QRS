module

public import TrueFourCycleForwardPivotGate
public import BookJointSurvivalBanPrune
@[expose] public section

/-! A clean completed forward run first lives on the original,
possibly switched pivot catalogue. Its paired probes never read any
preplanted disabled gate, so deleting that gate and changing just its
two clock values preserves the actual executed assay traces. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_completed_jobs_avoid_disabled_reads
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hDisabled : ∀ T∈os,enabled seed T=false → faceEdges T⊆seed)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (hZero : extraSnapshot P seed seen (forwardPaidCompilation P k jobs)=∅) :
    ∀ J∈jobs,∀ c o,Action.read c o∈
      (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1 →
      enabled seed (P.kind o)=true := by
  classical
  intro J hJ
  let full := forwardPaidCompilation P k jobs
  let H := forward_paid_compilation_chronology P k seen jobs hReady
  let L := H.birthLog P hHost hCanon hSeed
  let offers := os.toFinset
  have h0 : L.extra=∅ := (H.extraSnapshot_eq P hHost hCanon hSeed).symm.trans hZero
  have hE0 : L.asEnrollment.extra=∅ := h0
  have hNoMark : L.repairMarks offers=∅ := by
    simp [BirthLog.repairMarks,BirthLog.incidentBirthMarks,oneExtraContacts,
      multiExtraContacts,hE0,h0,extraSupport]
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hJ
  let idx : Fin jobs.length := ⟨i,hi⟩
  change jobs.get idx=J at he
  subst J
  obtain ⟨j,_,_,_,_,hPair,_,_,hNative⟩ := forward_zero_job_records_enabledMarks
    P k jobs hHost hCanon seen seed hSeed hReady hEnabled hTime hCommon offers hZero idx
  let J := jobs.get idx
  let root := P.next J.offer
  let xs := (timed J.get P.catalog P.next k root (J.get J.offer)).1
  have hSub : xs⊆full := fun a ha => List.mem_flatMap.mpr ⟨J,List.get_mem _ _,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩
  have hOff : ∀ e∈(P.data root).focus,e∉L.seed := by
    intro e he
    rw [hPair] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact L.bornEdge_not_seed j false
    · exact L.bornEdge_not_seed j true
  exact clean_forward_assay_avoids_seed_gate_reads P L offers H hSub
    (H.birthLog_enrolled P hHost hCanon hSeed) hHost
    (fun T hT => List.mem_toFinset.mpr hT) hDisabled hNoMark root
    (timed_causal _ _ _ _ _ _ ({root},∅) rfl) hNative hOff

theorem timed_drop_unread_gates_exact
    (get : O→ℝ) (catalog : C→List O) (next : O→C) (keep : C→O→Bool)
    (hinj : ∀ c a,a∈catalog c → ∀ b∈catalog c,get a=get b → a=b)
    (k : ℕ) (root : C) (t : ℝ)
    (hKept : ∀ c o,Action.read c o∈(timed get catalog next k root t).1 → keep c o=true) :
    timed get (fun c => (catalog c).filter (keep c)) next k root t =
      timed get catalog next k root t := by
  let xs := (timed get catalog next k root t).1
  have hC : Causal next ({root},∅) xs := timed_causal _ _ _ _ _ _ _ rfl
  have hInv : ∀ c o,Action.invoke c o∈xs → keep c o=true := by
    intro c o ho
    obtain ⟨a,b,he⟩ := List.append_of_mem ho
    have hRead := (he ▸ hC : Causal next ({root},∅) (a++Action.invoke c o::b)).invoke_has_read
    have hIn : Action.read c o∈xs := he.symm ▸ List.mem_append_left _ hRead
    exact hKept c o hIn
  rw [timed_prune_of_keep_invoked get catalog next keep hinj k root t hInv]
  have hFilt : xs.filter (retainAction keep)=xs := by
    apply List.filter_eq_self.mpr
    intro a ha
    cases a with
    | read c o => exact hKept c o ha
    | invoke _ _ => rfl
  rw [show (timed get catalog next k root t).1.filter (retainAction keep)=
    (timed get catalog next k root t).1 from hFilt]

theorem timed_same_values_on_catalog
    (x y : O→ℝ) (cat : C→List O) (next : O→C)
    (h : ∀ c o,o∈cat c → x o=y o) (k : ℕ) (root : C) (t : ℝ) :
    timed x cat next k root t=timed y cat next k root t := by
  induction k generalizing root t with
  | zero => rfl
  | succ k ih =>
    have hOrd : InvocationProgram.ordered x (cat root)=InvocationProgram.ordered y (cat root) := by
      unfold InvocationProgram.ordered
      rw [List.map_congr_left (fun o ho => congrArg (Prod.mk o) (h root o ho))]
    have hChild : (fun o v => timed x cat next k (next o) v)=
        (fun o v => timed y cat next k (next o) v) := funext fun o => funext (ih (next o))
    rw [timed,timed,hOrd,hChild]

theorem timed_drop_unread_gates_then_replace_their_values
    (get fresh : O→ℝ) (catalog : C→List O) (next : O→C) (keep : C→O→Bool)
    (hinj : ∀ c a,a∈catalog c → ∀ b∈catalog c,get a=get b → a=b)
    (hSame : ∀ c o,o∈catalog c → keep c o=true → get o=fresh o)
    (k : ℕ) (root : C) (t : ℝ)
    (hKept : ∀ c o,Action.read c o∈(timed get catalog next k root t).1 → keep c o=true) :
    timed fresh (fun c => (catalog c).filter (keep c)) next k root t =
      timed get catalog next k root t := by
  have he := timed_same_values_on_catalog get fresh (fun c => (catalog c).filter (keep c)) next
    (fun c o ho => hSame c o (List.mem_filter.mp ho).1 (List.mem_filter.mp ho).2) k root t
  exact he.symm.trans (timed_drop_unread_gates_exact get catalog next keep hinj k root t hKept)

end
end JSP960.TrueFourCycle
