module

public import TrueFourCycleForwardRows
public import TrueFourCycleForwardActualPivotPrune
@[expose] public section

/-! Positive-extra audit: a common forward mark whose purported new
label was already registered must meet an actual extra edge. Two-world
consumption capacity then limits the number of genuinely nonfresh
paid marks, independent of the number of eager reads. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C I : Type*} {g : Graph} {os : List Offer}

def forwardOldJobs (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (jobs : List (ForwardPaidJob O C)) : Finset (Fin jobs.length) :=
  Finset.univ.filter (fun i => (visit P (jobs.get i).caller (jobs.get i).offer).third∈
    advance P seen (forwardPaidCompilation P k (jobs.take i.val)))

theorem each_forward_old_job_meets_actual_extra
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer) :
    ∀ i∈forwardOldJobs P k seen jobs,∃ e∈faceEdges (P.kind (jobs.get i).offer),
      e∈extraSnapshot P seed seen (forwardPaidCompilation P k jobs) := by
  intro i hi
  let J := jobs.get i
  let B := jobs.take i.val
  let Q := jobs.drop (i.val+1)
  let pre := forwardPaidCompilation P k B
  let full := forwardPaidCompilation P k jobs
  have hOld : (visit P J.caller J.offer).third∈advance P seen pre :=
    (Finset.mem_filter.mp hi).2
  have hJobs : jobs=B++J::Q := by
    change jobs=jobs.take i.val++jobs.get i::jobs.drop (i.val+1)
    have hh := List.drop_eq_getElem_cons i.isLt
    change jobs.drop i.val=jobs.get i::jobs.drop (i.val+1) at hh
    rw [←hh,List.take_append_drop]
  have hSplit : full=pre++Action.read J.caller J.offer::Action.invoke J.caller J.offer::
      ((timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++
        forwardPaidCompilation P k Q) := by
    change forwardPaidCompilation P k jobs=_
    rw [hJobs,forward_paid_compilation_append]
    simp only [pre,forwardPaidCompilation,List.flatMap_cons,forwardPaidBlock,List.cons_append]
  have hInv : full=(pre++[Action.read J.caller J.offer])++Action.invoke J.caller J.offer::
      ((timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1++
        forwardPaidCompilation P k Q) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hSplit
  have hFull : Chronology P seen full := forward_paid_compilation_chronology P k seen jobs hReady
  have hAt := (hInv ▸ hFull : Chronology P seen _).at_invoke P
  have hKnown : coversFocus (advance P seen pre) (P.data J.caller).focus := by simpa using hAt.2
  have hBReady := forward_ready_append_prefix P B (J::Q) seen (hJobs ▸ hReady)
  have hBefore : ∀ A∈B,A.get A.offer < J.get J.offer := forward_prefix_clock_lt jobs hTime i
  have hLater : ∀ A∈B,∀ o,P.kind o=P.kind J.offer → J.get J.offer≤A.get o :=
    fun A hA o he => (hCommon A (List.take_subset _ _ hA) J (List.get_mem _ _) o he).ge
  obtain ⟨e,he,hX⟩ := already_opened_forward_label_forces_actual_extra P k B J.caller J.offer
    (J.get J.offer) seen seed hHost hCanon hSeed hBReady hBefore hLater hAt.1 hKnown
    (hEnabled J (List.get_mem _ _)) hOld
  have hMore := extraSnapshot_monotone_append P hHost (hSplit ▸ hFull) hCanon hSeed hX
  have hGlobal : e∈extraSnapshot P seed seen full := hSplit.symm ▸ hMore
  exact ⟨e,he,hGlobal⟩

theorem actual_forward_old_jobs_card
    (P : Presentation O C g os) (k : ℕ) (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ J∈jobs,enabled seed (P.kind J.offer)=true)
    (hTime : jobs.Pairwise (fun A B => A.get A.offer < B.get B.offer))
    (hCommon : ∀ A∈jobs,∀ B∈jobs,∀ p,P.kind p=P.kind B.offer → A.get p=B.get B.offer)
    (G : Finset Edge × Finset Edge) (raw : List I)
    (mark : I→SharedDeleteMark Edge) (ty : I→Offer)
    (hSame : ∀ i∈raw,(mark i).faces=faceEdges (ty i))
    (hActual : ∀ i : Fin jobs.length,∃ q∈activeTaggedDeleteTrace mark G raw,ty q=P.kind (jobs.get i).offer) :
    (forwardOldJobs P k seen jobs).card≤
      2*(extraSnapshot P seed seen (forwardPaidCompilation P k jobs)).card := by
  classical
  let A := forwardOldJobs P k seen jobs
  let name (i : Fin jobs.length) := P.kind (jobs.get i).offer
  let labels := A.image name
  let extras := extraSnapshot P seed seen (forwardPaidCompilation P k jobs)
  have hInj : Function.Injective name := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · have hOrd := (List.pairwise_iff_get.mp hTime) i j h
      exact (hOrd.ne (hCommon _ (List.get_mem _ _) _ (List.get_mem _ _) _ he)).elim
    · exact h
    · have hOrd := (List.pairwise_iff_get.mp hTime) j i h
      exact (hOrd.ne (hCommon _ (List.get_mem _ _) _ (List.get_mem _ _) _ he.symm)).elim
  have hB : labels⊆extras.biUnion (incidence labels) := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨e,he,heX⟩ := each_forward_old_job_meets_actual_extra
      P k jobs hHost hCanon seen seed hSeed hReady hEnabled hTime hCommon i hi
    exact Finset.mem_biUnion.mpr ⟨e,heX,Finset.mem_filter.mpr ⟨hT,he⟩⟩
  have hRow (e : Edge) : (incidence labels e).card≤2 := by
    apply true_active_catalogue_incidence_le_two G raw mark ty hSame
    intro T hT
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
    exact hActual i
  change A.card≤2*extras.card
  calc
    _ = labels.card := (Finset.card_image_of_injective _ hInj).symm
    _ ≤ (extras.biUnion (incidence labels)).card := Finset.card_le_card hB
    _ ≤ ∑ e∈extras,(incidence labels e).card := Finset.card_biUnion_le
    _ ≤ ∑ _∈extras,(2:ℕ) := Finset.sum_le_sum (fun e _ => hRow e)
    _ = _ := by simp [Nat.mul_comm]

end
end JSP960.TrueFourCycle
