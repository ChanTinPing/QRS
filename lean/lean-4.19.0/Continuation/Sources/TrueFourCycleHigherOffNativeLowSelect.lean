module

public import TrueFourCycleHigherOffNativePlanTotal
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem higher_off_native_low_selects {Root : Type*}
    {g : Graph} {os : List Offer} {B s : ℕ} (hi : ∀ U∈os,Eligible g U)
    (S : Finset (Fin 4)) (label : Fin s ≃ S) (roots : Fin s→Call Root g os B)
    (dummy : Call Root g os B) (k : ℕ) (corners : Fin 4↪ℕ) (seed : Finset Edge)
    (hS : S∈higherOrOppositeRims)
    (hSeed : seed=within (Finset.univ.map corners) g.toFinset)
    (hEnabled : ∀ U∈os,enabled seed U=true)
    (hF : ∀ i,(physicalCall (roots i)).focus={higherOffPhysicalRim corners (label i).val})
    (hL : ∀ i,higherOffPhysicalRim corners (label i).val∈seed)
    (hR : ∀ i,coversFocus (Finset.univ.map corners) (physicalCall (roots i)).focus)
    (hH : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hC : ∀ e∈g.toFinset,e.1<e.2)
    (x : OfferType os×Fin (s+1)→ℝ) :
    let P := actualPresentation Root g os B hi
    let xs := mixedTrace P k (higherOffPhysicalJobs roots x)
    let seen := Finset.univ.map corners
    let run (j : Fin 4) (b : Bool) :=
      timed (higherOffSelectedGet Prod.snd x (if b then higherOffActiveSlot label j else 0))
        P.catalog P.next k (higherOffActiveRoot label roots dummy j) 1
    let tr (j : Fin 4×Bool) := (run j.1 j.2).1
    let pool := fun j => higherOffReadTable (fun o : Address Root g os B=>o.2.val) tr j false ∪
      higherOffReadTable (fun o : Address Root g os B=>o.2.val) tr j true
    (extraSnapshot P seed seen xs).card<2 →
    ∃ i : Fin s, higherOffLeastIsolated S pool=some (label i).val := by
  intro P xs seen run tr pool ht
  let H := higher_off_physical_jobs_chronology hi roots k seen hR x
  have hSubSeed : seed⊆within seen g.toFinset := by rw [hSeed]
  let L := H.birthLog P hH hC hSubSeed
  have hc : L.extra.card≤1 := by
    rw [←H.extraSnapshot_eq P hH hC hSubSeed]
    change (extraSnapshot P seed seen xs).card ≤ 1
    omega
  have hExtra : ∃ e : Edge,L.extra⊆{e} := by
    by_cases hn : L.extra.Nonempty
    · obtain ⟨e,he⟩ := hn
      exact ⟨e, by
        have hh : {e}⊆L.extra := Finset.singleton_subset_iff.mpr he
        have hEq : ({e} : Finset Edge)=L.extra :=
          Finset.eq_of_subset_of_card_le hh (by simpa using hc)
        rw [hEq]⟩
    · exact ⟨(0,0),by rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp⟩
  obtain ⟨e,he⟩ := hExtra
  let job (j : Fin 4×Bool) : MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
    ⟨higherOffSelectedGet Prod.snd x (if j.2 then higherOffActiveSlot label j.1 else 0),
      higherOffActiveRoot label roots dummy j.1,1⟩
  have hJob (j : Fin s) (b : Bool) :
      job ((label j).val,b) = higherOffPhysicalJob roots x
        (if b then higherOffPrivateJob j else higherOffSharedJob j) := by
    cases b
    · simp [job,(higher_off_physical_job_pair_eq roots x j).1]
    · simp [job,(higher_off_physical_job_pair_eq roots x j).2]
  have hMember (j : Fin 4) (hj : j∈S) (b : Bool) : job (j,b)∈higherOffPhysicalJobs roots x := by
    obtain ⟨a,ha⟩ := label.surjective ⟨j,hj⟩
    have hja : (label a).val=j := congrArg Subtype.val ha
    rw [←hja,hJob]
    exact List.mem_ofFn.mpr ⟨_,rfl⟩
  have hFocus (j) (hj : j∈S) (b : Bool) :
      (P.data (job (j,b)).root).focus={higherOffPhysicalRim corners j} := by
    obtain ⟨a,ha⟩ := label.surjective ⟨j,hj⟩
    have hja : (label a).val=j := congrArg Subtype.val ha
    rw [←hja]
    simpa [P,job] using! hF a
  obtain ⟨j,hj,hAct,_⟩ := higher_off_actual_pooled_least_root P H hH hC hSeed hEnabled corners
    rfl S hS job k
    (fun j hj b z hz=>(mixed_job_trace_sublist P k _ _ (hMember j hj b)).subset hz)
    hFocus (fun j hj=>by
      obtain ⟨a,ha⟩ := label.surjective ⟨j,hj⟩
      have hja : (label a).val = j := congrArg (fun u : ↥S => u.val) ha
      rw [←hja]
      exact hL a) e hSubSeed he
  obtain ⟨a,ha⟩ := label.surjective ⟨j,hAct⟩
  refine ⟨a,?_⟩
  rw [show (label a).val=j from congrArg Subtype.val ha]
  simpa only [higher_off_least_ignores_inactive] using! hj

#print axioms higher_off_native_low_selects
end
end JSP960.TrueFourCycle
