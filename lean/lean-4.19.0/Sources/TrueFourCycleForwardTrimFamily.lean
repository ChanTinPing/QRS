module

public import TrueFourCycleForwardZeroFork
public import BookJointSurvivalReducedFamily
public import BookJointSurvivalZeroCanonical
@[expose] public section

/-! Reduce the actual clean forward family to independently addressable
trimmed cavity calls. This is scored on the same physical priorities;
fresh root reset is legitimate only after proving that all fixed core
triangles were never positively invoked. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def ForwardPaidJob.markKind {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (J : ForwardPaidJob (Address Root g os B) (Call Root g os B)) : Offer :=
  J.offer.2.val

set_option maxHeartbeats 900000 in
theorem canonical_reduce_clean_forward_family
    {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (prio : Offer→ℝ) (hPrio : Function.Injective (fun z : OfferType os => prio z.val))
    (k : ℕ) (jobs : List (ForwardPaidJob (Address Root g os B) (Call Root g os B)))
    (seen : Finset ℕ) (seed : Finset Edge)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2) (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hReady : ForwardJobsReady (actualPresentation Root g os B hinit) seen jobs)
    (hClock : ∀ J∈jobs,J.get=fun o => prio o.2.val)
    (hTime : jobs.Pairwise (fun A U => A.get A.offer < U.get U.offer))
    (hPrev : ∀ i : Fin jobs.length,∀ e∈(physicalCall (jobs.get i).caller).focus,
      e∈seed ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (jobs.get j).markKind)
    (hDepth : ∀ J∈jobs,k+(nextCall J.offer).history.back.length≤B+1)
    (hPass : ∀ J∈jobs,(timed J.get catalog nextCall k (nextCall J.offer) (J.get J.offer)).2=true)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (forwardPaidCompilation (actualPresentation Root g os B hinit) k jobs)=∅) :
    let ban := (jobs.map ForwardPaidJob.markKind).toFinset
    certifiedFiber (Addr := fun _ : Fin jobs.length => Address Unit g (trimOffers os ban) B)
      (fun j (_ : Unit) =>
        (reducedAssay ban k ((jobs.get j).get (jobs.get j).offer) (nextCall (jobs.get j).offer)).run
          (fun a => prio a.2.val))
      (fun p => p.2.2.val) () := by
  classical
  intro ban
  let P := actualPresentation Root g os B hinit
  let full := forwardPaidCompilation P k jobs
  let hFull := forward_paid_compilation_chronology P k seen jobs hReady
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hCommon : ∀ A∈jobs,∀ J∈jobs,∀ p,P.kind p=P.kind J.offer → A.get p=J.get J.offer := by
    intro A hA J hJ p he
    rw [hClock A hA,hClock J hJ]
    exact congrArg prio he
  have hFactor : ∀ J∈jobs,∃ q : Offer→ℝ,J.get=q ∘ P.kind :=
    fun J hJ => ⟨prio,hClock J hJ⟩
  have hC := forward_zero_fork_closed_certificate P k jobs hHost hCanon seen seed hSeed
    hReady hEnabled hTime hCommon hFactor hPrev (canonical_catalog_type_injective hinit)
    os.toFinset (fun T hT => List.mem_toFinset.mpr hT) hZero
  let blocks (j : Fin jobs.length) :=
    let J := jobs.get j
    (timed J.get catalog nextCall k (nextCall J.offer) (J.get J.offer)).1
  let old (j : Fin jobs.length) : List Offer := ((reads (blocks j)).filter
    (fun o => decide (o.2.val∉ban))).map (fun o => o.2.val)
  let new (j : Fin jobs.length) := ((reducedAssay ban k
    ((jobs.get j).get (jobs.get j).offer) (nextCall (jobs.get j).offer)).run
      (fun a => prio a.2.val))
  have hTrim (j : Fin jobs.length) : ((new j).1.map (fun a => a.2.val)).Perm (old j) ∧
      (new j).2=true := by
    let J := jobs.get j
    let c := nextCall J.offer
    have hMem : J∈jobs := List.get_mem _ _
    have hJBan : J.markKind∈ban := List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hMem,rfl⟩)
    let d := reducedRoot ban c
    have hParen : (physicalCall c).parent=none ∨
        ∃ T∈ban,(physicalCall c).parent=some T := Or.inr ⟨J.markKind,hJBan,rfl⟩
    have hMatch := fresh_root_matches_banned_parent ban c d
      (reducedRoot_focus ban c).symm hParen (reducedRoot_parent ban c)
    have hGet := hClock _ hMem
    have hDo (a : Call Root g os B) (o : Address Root g os B)
        (ho : Action.invoke a o∈blocks j) : o.2.val∉ban := by
      intro hBad
      obtain ⟨J',hj',he⟩ := List.mem_map.mp (List.mem_toFinset.mp hBad)
      obtain ⟨i,hI,hi⟩ := List.mem_iff_getElem.mp hj'
      have hF : jobs.get ⟨i,hI⟩=J' := hi
      exact hC.2 j ⟨i,hI⟩ a o ho (hF.symm ▸ he.symm)
    have hh := retained_assay_trim_reset hinit ban (fun z => prio z.val) hPrio k (J.get J.offer)
      c d hMatch
      (fun a o ho => hDo a o (by
        have hv : (timed (fun o : Address Root g os B => prio o.2.val) catalog nextCall k c
          (J.get J.offer)).1=blocks j := by change _=(timed J.get _ _ _ c (J.get J.offer)).1; rw [hGet]
        exact hv ▸ ho))
    obtain ⟨hp,hb⟩ := hh
    have hExact := timed_reads (fun a : Address Unit g (trimOffers os ban) B => prio a.2.val)
      catalog nextCall k d (J.get J.offer)
    have hPerm := hp.map (Subtype.val : OfferType os→Offer)
    simp only [List.map_map,Function.comp_def] at hPerm
    change ((reads (timed (fun a : Address Unit g (trimOffers os ban) B => prio a.2.val)
      catalog nextCall k d (J.get J.offer)).1).map (fun a => a.2.val)).Perm
      ((((reads (timed (fun o : Address Root g os B => prio o.2.val)
        catalog nextCall k c (J.get J.offer)).1).filter (fun o => decide (o.2.val∉ban)))).map
        (fun o => o.2.val)) at hPerm
    have hR : (reads (timed (fun a : Address Unit g (trimOffers os ban) B => prio a.2.val)
      catalog nextCall k d (J.get J.offer)).1) = (new j).1 := congrArg Prod.fst hExact
    have hOld : (timed (fun o : Address Root g os B => prio o.2.val)
        catalog nextCall k c (J.get J.offer)).1=blocks j := by
      change _=(timed J.get _ _ _ c (J.get J.offer)).1
      rw [hGet]
    rw [hR,hOld] at hPerm
    refine ⟨hPerm,(congrArg Prod.snd hExact).symm.trans (hb.trans ?_)⟩
    have hB : (timed (fun o : Address Root g os B => prio o.2.val)
        catalog nextCall k c (J.get J.offer)).2 =
        (timed J.get catalog nextCall k c (J.get J.offer)).2 := by rw [hGet]
    exact hB.trans (hPass J hMem)
  have hSub (j : Fin jobs.length) : blocks j⊆full := by
    intro a ha
    exact List.mem_flatMap.mpr ⟨jobs.get j,List.get_mem _ _,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩
  have hBND (j : Fin jobs.length) : (blocks j).Nodup := by
    let J := jobs.get j
    have h := timed_canonical_book_nodup J.get k (J.get J.offer) [nextCall J.offer]
      (by simp) (fun c hc => by
        obtain rfl := List.mem_singleton.mp hc
        exact hDepth J (List.get_mem _ _))
    have hp := hPass J (List.get_mem _ _)
    change (timed J.get catalog nextCall k (nextCall J.offer) (J.get J.offer)).1.Nodup
    simpa only [timedBook,hp,ite_true,List.append_nil] using h
  have hND (j : Fin jobs.length) : (old j).Nodup := by
    have ha : ((reads (blocks j)).map (fun o => o.2.val)).Nodup := by
      apply physically_unique_reads _ (hBND j)
      intro c o d p hoc hpd he
      obtain ⟨_,rfl⟩ := hC.1 j j c o d p hoc hpd he
      have hc := hFull.read_focus_known_at_end P (hSub j hoc)
      have hd := hFull.read_focus_known_at_end P (hSub j hpd)
      exact ⟨(catalog_mem.mp hc.1).1.symm.trans (catalog_mem.mp hd.1).1,rfl⟩
    exact ((List.filter_sublist).map (fun o : Address Root g os B => o.2.val)).nodup ha
  have hOldDis (j i : Fin jobs.length) (hne : j≠i) : (old j).Disjoint (old i) := by
    apply List.disjoint_left.mpr
    intro f hF hG
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hF
    obtain ⟨p,hp,hf⟩ := List.mem_map.mp hG
    obtain ⟨c,hc⟩ := mem_reads_iff.mp (List.mem_of_mem_filter ho)
    obtain ⟨d,hd⟩ := mem_reads_iff.mp (List.mem_of_mem_filter hp)
    exact hne (hC.1 j i c o d p hc hd (he.trans hf.symm)).1
  refine ⟨fun j => (hTrim j).2,fun j => (hTrim j).1.nodup_iff.mpr (hND j),?_⟩
  intro j i hne
  apply List.disjoint_left.mpr
  intro f hj hi
  exact List.disjoint_left.mp (hOldDis j i hne)
    ((hTrim j).1.mem_iff.mp hj) ((hTrim i).1.mem_iff.mp hi)

end
end JSP960.TrueFourCycle
