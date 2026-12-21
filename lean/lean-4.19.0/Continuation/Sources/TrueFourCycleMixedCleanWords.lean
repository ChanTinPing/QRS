module

public import TrueFourCycleMixedZeroExtraReads
public import BookJointSurvivalCertificateProduct
public import BookSingleSurvivalReplay
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

/-- Directly discharges the read-word part of
`fixed_assay_certificate_clock_bound`, with arbitrary mixed horizons
and the unchanged single physical key per offered triangle. -/
theorem mixed_clean_private_read_words
    {J Root V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ)
    (jobs : J→MixedJob (Address Root g os L) (Call Root g os L) V)
    (Js : List (MixedJob (Address Root g os L) (Call Root g os L) V))
    (hMem : ∀ j, jobs j ∈ Js)
    (hRoot : Function.Injective (fun j=>(jobs j).root.root))
    (hTags : (Js.map (fun Z=>Z.root.root)).Nodup)
    (hDepth : ∀ Z∈Js,k+Z.root.history.back.length≤L+1)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (hSeen : ∀ Z∈Js,coversFocus seen (physicalCall Z.root).focus)
    (hDis : ∀ Z∈Js,∀ Q∈Js,Z.root≠Q.root→Disjoint (physicalCall Z.root).focus (physicalCall Q.root).focus)
    (hZero : extraSnapshot (actualPresentation Root g os L hinit) seed seen
      (mixedTrace (actualPresentation Root g os L hinit) k Js)=∅) :
    let W := fun j =>
      (((callScan (jobs j).root k (jobs j).cutoff).run (jobs j).get).1).map Prod.snd
    (∀ j,(W j).Nodup) ∧ ∀ j q,j≠q → (W j).Disjoint (W q) := by
  let P := actualPresentation Root g os L hinit
  intro W
  have hU := actual_mixed_zero_extra_reads_unique hinit k Js seed seen hCanon hSeed
    hEnabled hTags hDepth hSeen hDis hZero
  have hU' (j q : J) (c : Call Root g os L) (o : Address Root g os L)
      (d : Call Root g os L) (p : Address Root g os L)
      (ho : Action.read c o ∈ mixedJobTrace P k (jobs j))
      (hp : Action.read d p ∈ mixedJobTrace P k (jobs q)) (hOp : o.2=p.2) :
      (c,o)=(d,p) :=
    hU c o d p ((mixed_job_trace_sublist P k Js (jobs j) (hMem j)).subset ho)
      ((mixed_job_trace_sublist P k Js (jobs q) (hMem q)).subset hp) (congrArg Subtype.val hOp)
  have hW (j : J) : W j = (reads (mixedJobTrace P k (jobs j))).map Prod.snd := by
    exact congrArg (fun x => x.1.map Prod.snd)
      (timed_reads (jobs j).get catalog nextCall k (jobs j).root (jobs j).cutoff).symm
  have hND := actual_mixed_root_tag_nodup hinit k Js hTags hDepth
  refine ⟨?_,?_⟩
  · intro j
    rw [hW j]
    exact physically_unique_reads Prod.snd
      ((mixed_job_trace_sublist P k Js (jobs j) (hMem j)).nodup hND)
      (fun c o d p ho hp hOp => Prod.mk.inj (hU' j j c o d p ho hp hOp))
  · intro j q hne
    rw [hW j,hW q]
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,hp,hOp⟩ := List.mem_map.mp hy
    obtain ⟨c,hc⟩ := mem_reads_iff.mp ho
    obtain ⟨d,hd⟩ := mem_reads_iff.mp hp
    have hAddr := congrArg Prod.snd (hU' j q c o d p hc hd hOp.symm)
    have hj := timed_canonical_action_root (jobs j).get k (jobs j).cutoff (jobs j).root hc
    have hq := timed_canonical_action_root (jobs q).get k (jobs q).cutoff (jobs q).root hd
    exact hne (hRoot (hj.symm.trans ((congrArg (fun u : Address Root g os L => u.1.root) hAddr).trans hq)))

end
end JSP960.TrueFourCycle
