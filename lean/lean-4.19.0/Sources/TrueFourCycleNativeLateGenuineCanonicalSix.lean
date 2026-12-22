module

public import TrueFourCycleNativeLateGenuineActualPaths
public import TrueFourCycleCanonicalSeedSixModerateUnion
public import TrueFourCycleCanonicalSeedSixOverflow
public import TrueFourCycleNativeTerminalHighTransport
@[expose] public section

/-! The literal genuine six-tape brace is the already charged
canonical six-job law, even on failed histories. This identification
is pointwise in the raw tape and uses no extra acceptance event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem six_brace_raw_selector_slot
    (phys : OfferType os≃Fin m) (T U : OfferType os) (j : Fin 6) :
    sixBracePick phys.symm (phys T) j U.val=
      finTwoEquiv.symm ((sixSelectorMode j).pick phys T U) := by
  have h : U.val∈os.toFinset := U.property
  have hLift (f : Fin m→Bool) :
      liftBracePick phys.symm (phys T) f U.val=finTwoEquiv.symm (f (phys U)) := by
    unfold liftBracePick
    rw [dite_eq_left h]
    rfl
  have hThreshold (k j : ℕ) : (if j < k then false else true) = decide (k ≤ j) := by
    by_cases hj : j < k
    · rw [ite_eq_left hj, decide_eq_false (not_le_of_gt hj)]
    · rw [ite_eq_right hj, decide_eq_true (le_of_not_gt hj)]
  fin_cases j
  · refine (hLift (fun _=>false)).trans ?_
    simp [sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector]
  · refine (hLift (fun j=>decide (j=phys T))).trans ?_
    by_cases he : phys U=phys T <;>
      simp [sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector,he]
  · refine (hLift (fun j=>if j.val<(phys T).val+1 then false else true)).trans ?_
    exact congrArg finTwoEquiv.symm (hThreshold ((phys T).val + 1) (phys U).val)
  · refine (hLift (fun j=>if j.val<(phys T).val then false else true)).trans ?_
    exact congrArg finTwoEquiv.symm (hThreshold (phys T).val (phys U).val)
  · refine (hLift (fun j=>if j.val<(phys T).val+1 then false else true)).trans ?_
    exact congrArg finTwoEquiv.symm (hThreshold ((phys T).val + 1) (phys U).val)
  · refine (hLift (fun j=>if j.val<(phys T).val then false else true)).trans ?_
    exact congrArg finTwoEquiv.symm (hThreshold (phys T).val (phys U).val)


theorem true_raw_six_jobs_are_canonical
    (hinit : ∀ T∈os,Eligible g T)
    (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    List.ofFn (trueRawSixJob phys T r t x)=
      actualSixCanonicalJobs hinit phys.symm (phys T) (nativeFin2Tape x)
        (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) := by
  let P := actualPresentation Root g os B hinit
  let J := actualSixCanonicalJobs hinit phys.symm (phys T) (nativeFin2Tape x)
    (r 0) (r 1) (r 2) (t 0) (t 1) (t 2)
  have hLen : J.length=6 := rfl
  change List.ofFn (trueRawSixJob phys T r t x)=J
  apply List.ext_get
  · simpa only [List.length_ofFn] using hLen.symm
  intro i hi hj
  let j : Fin 6 := ⟨i,by simpa only [List.length_ofFn] using hi⟩
  have hJob := six_brace_jobs_are_exactly_rawReplica P phys.symm (phys T) (nativeFin2Tape x)
    (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) j
  have hG : (J.get ⟨i,hj⟩).get=(trueRawSixJob phys T r t x j).get := by
    change (J.get (Fin.cast hLen.symm j)).get=_
    have hJob' : (J.get (Fin.cast hLen.symm j)).get=
        rawReplicaPriority os (nativeFin2Tape x) (sixBracePick phys.symm (phys T) j)∘P.kind := hJob
    rw [hJob']
    funext o
    change rawReplicaPriority os (nativeFin2Tape x) (sixBracePick phys.symm (phys T) j) o.2.val=_
    rw [rawReplicaPriority_on_type,six_brace_raw_selector_slot]
    change x (o.2,decide ((finTwoEquiv.symm ((sixSelectorMode j).pick phys T o.2)).val=1))=
      x (o.2,(sixSelectorMode j).pick phys T o.2)
    congr 2
    cases (sixSelectorMode j).pick phys T o.2 <;> rfl
  have hRT (a : Fin 6) :
      (J.get (Fin.cast hLen.symm a)).root=(trueRawSixJob phys T r t x a).root ∧
      (J.get (Fin.cast hLen.symm a)).cutoff=(trueRawSixJob phys T r t x a).cutoff := by
    fin_cases a <;> exact ⟨rfl,rfl⟩
  obtain ⟨hR,hT⟩ := hRT j
  change (J.get ⟨i,hj⟩).root= (trueRawSixJob phys T r t x j).root at hR
  change (J.get ⟨i,hj⟩).cutoff= (trueRawSixJob phys T r t x j).cutoff at hT
  rw [List.get_ofFn]
  change trueRawSixJob phys T r t x j=J.get ⟨i,hj⟩
  cases h₁ : trueRawSixJob phys T r t x j
  cases h₂ : J.get ⟨i,hj⟩
  simpa only [h₁,h₂,MixedJob.mk.injEq] using And.intro hG.symm (And.intro hR.symm hT.symm)

end
end JSP960.TrueFourCycle

