module

public import TrueFourCycleNativeLateCoupledSix
public import TrueFourCycleNativeLateFiberCollapse
public import TrueFourCycleNativePredictableCoordInjective
public import TrueFourCycleActualTwoActivePaths
public import TrueFourCycleNativeLateGenuineAbsorbedReplay
@[expose] public section

/-! A marked genuine physical loss necessarily includes two active
paths, in the original six scanners with their actual phase clocks.
The pullback does not use geometric cleanliness or change the tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def trueRawSixJob (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (j : Fin 6) : MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
  ⟨fun o=>x (o.2,(sixSelectorMode j).pick phys T o.2),
     r (sixSelectorRoot j),t (sixSelectorRoot j)⟩

theorem trueRawSixJobs_eq_scoped_physical_pullback
    (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    (sixGroupedPhysicalStages phys T r t).map
      (fromScopedStage seed ban (x∘scopedReplayClockPhysical ban))=
      List.ofFn (trueRawSixJob phys T r t x) := by
  rw [six_grouped_jobs_eq_physical_jobs]
  apply congrArg List.ofFn
  funext j
  have h : (fun (a : Address Root g os B) =>
      (x∘scopedReplayClockPhysical ban)
        (logicalMarkerOf seed ban a,(sixSelectorMode j).pick phys T a.2)) =
      (trueRawSixJob phys T r t x j).get := by
    funext a
    change x (scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban a
      ((sixSelectorMode j).pick phys T a.2)))=_
    rw [predictableScopedReplayClock_physical]
    rfl
  exact congrArg (fun get=>MixedJob.mk get (r (sixSelectorRoot j)) (t (sixSelectorRoot j))) h

theorem genuine_six_selectors_agree_off_pivot
    (phys : OfferType os≃Fin m) (T U : OfferType os) (hU : U≠T) :
    (sixSelectorMode 0).pick phys T U=(sixSelectorMode 1).pick phys T U ∧
    (sixSelectorMode 2).pick phys T U=(sixSelectorMode 3).pick phys T U ∧
    (sixSelectorMode 4).pick phys T U=(sixSelectorMode 5).pick phys T U := by
  have hne : (phys U).val≠(phys T).val := fun h=>hU (phys.injective (Fin.ext h))
  have hle : ((phys T).val+1≤(phys U).val)↔((phys T).val≤(phys U).val) := by omega
  change scopedFullSelector phys (phys T) false U=scopedFullSelector phys (phys T) true U ∧
    decide ((phys T).val+1≤(phys U).val)=decide ((phys T).val≤(phys U).val) ∧
    decide ((phys T).val+1≤(phys U).val)=decide ((phys T).val≤(phys U).val)
  simp [scopedFullSelector,show phys U≠phys T from fun h=>hU (phys.injective h),hle]

private theorem genuine_paired_paths_of_distinct_job_bits
    (hinit : ∀ T∈os,Eligible g T) (q : ℕ)
    (J K : MixedJob (Address Root g os B) (Call Root g os B) ℝ)
    (hl : J.root=K.root) (ht : J.cutoff=K.cutoff)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hJ : J∈Js) (hK : K∈Js) (T : OfferType os)
    (hAgree : ∀ o : Address Root g os B,o.2≠T→J.get o=K.get o)
    (hBits : (timed J.get catalog nextCall q J.root J.cutoff).2 ≠
      (timed K.get catalog nextCall q J.root J.cutoff).2) :
    BracePairedInJobs (actualPresentation Root g os B hinit) q T.val Js J.root J.cutoff := by
  let c := J.root
  let u := J.cutoff
  have hJL : MixedJob.mk J.get c u∈Js := by cases J; exact hJ
  have hKR : MixedJob.mk K.get c u∈Js := by
    change MixedJob.mk K.get J.root J.cutoff∈Js
    rw [hl,ht]
    cases K
    exact hK
  have hA : ∀ o : Address Root g os B,o.2.val≠T.val→J.get o=K.get o :=
    fun o hn=>hAgree o (fun h=>hn (congrArg Subtype.val h))
  have hSc (get : Address Root g os B→ℝ) :
      (timed get catalog nextCall q c u).2=
        (scannerVisits (catalog∘nextCall) get q u (catalog c)).2 :=
    congrArg Prod.snd (timed_forget get catalog nextCall q c u)
  change (timed J.get catalog nextCall q c u).2≠
    (timed K.get catalog nextCall q c u).2 at hBits
  rw [hSc,hSc] at hBits
  cases hJL' : (scannerVisits (catalog∘nextCall) J.get q u (catalog c)).2 <;>
    cases hKR' : (scannerVisits (catalog∘nextCall) K.get q u (catalog c)).2
  · exact (hBits (hJL'.trans hKR'.symm)).elim
  · exact ⟨K.get,J.get,hKR,hJL,
      paired_pivot_path_of_signed_difference _ (fun o : Address Root g os B=>o.2.val)
        T.val q K.get J.get (fun o hn=>(hA o hn).symm) u (catalog c) hKR' hJL'⟩
  · exact ⟨J.get,K.get,hJL,hKR,
      paired_pivot_path_of_signed_difference _ (fun o : Address Root g os B=>o.2.val)
        T.val q J.get K.get hA u (catalog c) hJL' hKR'⟩
  · exact (hBits (hJL'.trans hKR'.symm)).elim

set_option maxHeartbeats 5000000 in
theorem genuine_nonzero_six_pullback_has_two_actual_marked_paths
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (T : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    let s := sixGroupedPhysicalStages phys T r t
    let y := x∘scopedReplayClockPhysical ban
    let Js := s.map (fromScopedStage seed ban y)
    let P := actualPresentation Root g os B hinit
    signedSixReadout ((scopedCatalogueAnswerHistory catalog seed ban q s).run y).2≠0 →
      BracePairedInJobs P q T.val Js (r 0) (t 0) ∧
      ∃ j : Fin 3,j≠0 ∧ BracePairedInJobs P q T.val Js (r j) (t j) := by
  classical
  intro s y Js P hScore
  let J := trueRawSixJob phys T r t x
  have hJ : Js=List.ofFn J := trueRawSixJobs_eq_scoped_physical_pullback seed ban phys T r t x
  let bit (j : Fin 6) := (timed (J j).get catalog nextCall q (J j).root (J j).cutoff).2
  have hB : ((scopedCatalogueAnswerHistory catalog seed ban q s).run y).2=List.ofFn bit := by
    rw [scoped_six_actual_answer_list]
    apply congrArg List.ofFn
    funext j
    change (timed (fun (o : Address Root g os B) =>
      y (logicalMarkerOf seed ban o,(sixSelectorMode j).pick phys T o.2))
      catalog nextCall q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2=_
    congr 2
    funext o
    change x (scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban o
      ((sixSelectorMode j).pick phys T o.2)))=_
    rw [predictableScopedReplayClock_physical]
    rfl
  rw [hB,signedSixReadout_ofFn] at hScore
  have h0 : bit 0≠bit 1 := by
    intro he
    exact hScore (by unfold sixSignedScore; rw [he,sub_self,zero_mul])
  have hRest : bit 2≠bit 3∨bit 4≠bit 5 := by
    by_cases h₂ : bit 2=bit 3
    · by_cases h₄ : bit 4=bit 5
      · exact (hScore (by unfold sixSignedScore; simp only [h₂,h₄,sub_self,zero_mul,mul_zero,add_zero])).elim
      · exact Or.inr h₄
    · exact Or.inl h₂
  have hMem (j : Fin 6) : J j∈Js := hJ.symm ▸ List.mem_ofFn.mpr ⟨j,rfl⟩
  have go (a b : Fin 6) (he : sixSelectorRoot a=sixSelectorRoot b)
      (hAgree : ∀ U : OfferType os,U≠T→(sixSelectorMode a).pick phys T U=(sixSelectorMode b).pick phys T U)
      (hDiff : bit a≠bit b) :
      BracePairedInJobs P q T.val Js (r (sixSelectorRoot a)) (t (sixSelectorRoot a)) := by
    apply genuine_paired_paths_of_distinct_job_bits hinit q (J a) (J b)
      (congrArg r he) (congrArg t he) Js (hMem a) (hMem b) T
    · intro o ho
      exact congrArg (fun v=>x (o.2,v)) (hAgree o.2 ho)
    · change bit a≠(timed (J b).get catalog nextCall q (r (sixSelectorRoot a))
        (t (sixSelectorRoot a))).2
      rw [he]
      exact hDiff
  refine ⟨go 0 1 (by decide) (fun U hU=>(genuine_six_selectors_agree_off_pivot phys T U hU).1)
    h0,?_⟩
  rcases hRest with h|h
  · exact ⟨1,by decide,go 2 3 (by decide)
      (fun U hU=>(genuine_six_selectors_agree_off_pivot phys T U hU).2.1) h⟩
  · exact ⟨2,by decide,go 4 5 (by decide)
      (fun U hU=>(genuine_six_selectors_agree_off_pivot phys T U hU).2.2) h⟩

end
end JSP960.TrueFourCycle

