module

public import TrueFourCycleThinPositiveOldShortAnnealed
public import TrueFourCycleThinPositiveOldLongAnnealed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

def offThinOriginalPositiveOldRetained (N d J L : ℕ) (G : Graph) (base : Offer)
    (short : Bool) (z : DegreeGateHostMarkedObject) : Prop :=
  offThinOriginalMarkTag N d L G base z=.returnOld ∧
    0<longInjectiveCommonCount z ∧
    z.2.1.1.length+(z.2.1.2.length-longInjectiveCommonCount z)≤J ∧
    decide (longInjectiveRawRect L z)=short

private theorem off_thin_old_cell_layout_fields
    (N d : ℕ) (G : Graph) (base : Offer) (w : OffThinForkLayout)
    (z : DegreeGateHostMarkedObject) (hz : z∈offThinPositiveOldCell N d G base w) :
    z.2.1.1.length=w.1+1+w.2.1 ∧ z.2.1.2.length=w.1+1+w.2.2 ∧
      longInjectiveCommonCount z=w.1+1 := by
  obtain ⟨hZ,_⟩ := (off_thin_positive_old_cell_mem N d G base w z).mp hz
  obtain ⟨_,_,hL,hR,hK⟩ := longInjective_native_sector_unpack N d _ _ _ G z hZ
  exact ⟨hL,hR,longInjective_common_count_unique _ _ hK⟩

private theorem off_thin_old_cut_cost_cases (J L : ℕ) (short : Bool) (w : OffThinForkLayout) :
    w∈(if short then offThinForkShortRetained J L else offThinForkLongRetained J L) ↔
      offThinForkTotal w+1≤J ∧ decide (w.2.1≤L ∧ w.2.2≤L)=short := by
  cases short
  · simp only [Bool.false_eq_true,ite_false,off_thin_fork_long_retained_mem,
      decide_eq_false_iff_not,not_and_or,not_le]
  · simp [off_thin_fork_short_retained_mem]

/-- Recover the native old class from the canonical original tag,
positive common count, retained total and arm rectangle. -/
theorem off_thin_positive_old_original_member_iff
    (N d J L : ℕ) (G : Graph) (base : Offer) (short : Bool) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinPositiveOldBank N d G base
      (if short then offThinForkShortRetained J L else offThinForkLongRetained J L) ↔
      offThinOriginalPositiveOldRetained N d J L G base short z := by
  unfold offThinOriginalPositiveOldRetained offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left hNative]
  constructor
  · intro hz
    obtain ⟨⟨k,a,b⟩,hw,hCell⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hL,hR,hK⟩ := off_thin_old_cell_layout_fields N d G base (k,a,b) z hCell
    change z.2.1.1.length=k+1+a at hL
    change z.2.1.2.length=k+1+b at hR
    change longInjectiveCommonCount z=k+1 at hK
    obtain ⟨hZ,hOld⟩ := (off_thin_positive_old_cell_mem N d G base (k,a,b) z).mp hCell
    have hKeep := (off_thin_old_cut_cost_cases J L short (k,a,b)).mp hw
    change k+a+b+1≤J ∧ decide (a≤L ∧ b≤L)=short at hKeep
    have hTag := (off_thin_return_old_cutoff_iff N d (k+1+a) (k+1+b) (k+1)
      0 (offThinRectangleCutoff L z) G base ⟨z,hZ⟩).mp hOld
    refine ⟨?_,by omega,by omega,?_⟩
    · exact (off_thin_native_selected_sector_at_coordinates N d (k+1+a) (k+1+b) (k+1)
        (offThinRectangleCutoff L z) G base z hZ hNative).symm.trans hTag
    · simpa only [longInjectiveRawRect,hL,hR,hK,
        show k+1+a-(k+1)=a by omega,show k+1+b-(k+1)=b by omega] using hKeep.2
  · rintro ⟨hTag,hK,hClip,hRect⟩
    let n := longInjectiveCommonCount z
    let k := n-1
    let a := z.2.1.1.length-n
    let b := z.2.1.2.length-n
    have H := longInjective_common_count_spec z.2.1.1 z.2.1.2
    have hK' : n=k+1 := by unfold k; omega
    have hL : z.2.1.1.length=k+1+a := by
      have h := H.1
      change n≤z.2.1.1.length at h
      unfold a
      omega
    have hR : z.2.1.2.length=k+1+b := by
      have h := H.2.1
      change n≤z.2.1.2.length at h
      unfold b
      omega
    have hW : (k,a,b)∈(if short then offThinForkShortRetained J L else offThinForkLongRetained J L) := by
      rw [off_thin_old_cut_cost_cases]
      change k+a+b+1≤J ∧ decide (a≤L ∧ b≤L)=short
      refine ⟨?_,?_⟩
      · change z.2.1.1.length+b≤J at hClip
        omega
      · have hDec : decide (a≤L ∧ b≤L)=decide (longInjectiveRawRect L z) := by
          by_cases h : a≤L ∧ b≤L
          · have hRaw : longInjectiveRawRect L z := h
            simp [h,hRaw]
          · have hRaw : ¬longInjectiveRawRect L z := h
            simp [h,hRaw]
        exact hDec.trans hRect
    have hKz : longInjectiveCommonCount z=k+1 := hK'
    have hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G := by
      simpa only [hL,hR,hKz] using hNative
    have hTag' : offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1)
        (offThinRectangleCutoff L z) G base ⟨z,hZ⟩=.returnOld := by
      exact (off_thin_native_selected_sector_at_coordinates N d (k+1+a) (k+1+b) (k+1)
        (offThinRectangleCutoff L z) G base z hZ hNative).trans hTag
    have hOld := (off_thin_return_old_cutoff_iff N d (k+1+a) (k+1+b) (k+1)
      (offThinRectangleCutoff L z) 0 G base ⟨z,hZ⟩).mp hTag'
    exact Finset.mem_biUnion.mpr ⟨(k,a,b),hW,
      (off_thin_positive_old_cell_mem N d G base (k,a,b) z).mpr ⟨hZ,hOld⟩⟩

theorem off_thin_positive_old_score_original_partition
    (N d J L : ℕ) (G : Graph) (base : Offer) (short : Bool)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    (if short then offThinPositiveOldShortScore N d J L G base else
      offThinPositiveOldLongScore N d J L G base)=
      offThinNativeSignedSector N d G base
        (fun z=>decide (offThinOriginalPositiveOldRetained N d J L G base short z)) true := by
  have hField :
      (if short then offThinPositiveOldShortScore N d J L G base else
        offThinPositiveOldLongScore N d J L G base)=
      offThinPositiveOldSignedScore N d G base
        (if short then offThinForkShortRetained J L else offThinForkLongRetained J L) := by
    cases short <;> rfl
  rw [hField]
  let B := offThinPositiveOldBank N d G base
    (if short then offThinForkShortRetained J L else offThinForkLongRetained J L)
  have hBank (e : Edge) (he : e∈G.toFinset) (τ : Offer) :
      (longInjectiveOriginalRootMarkBank N d G e τ).filter (fun z=>decide (z∈B)=true)=
        (longInjectiveOriginalRootMarkBank N d G e τ).filter
          (fun z=>decide (offThinOriginalPositiveOldRetained N d J L G base short z)=true) := by
    ext z
    by_cases hz : z∈longInjectiveOriginalRootMarkBank N d G e τ
    · have hFull := longInjective_original_root_mark_native_sector N d G e τ
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),
          List.mem_toFinset.mp he⟩) z hz
      simp only [Finset.mem_filter,hz,true_and,decide_eq_true_eq]
      exact off_thin_positive_old_original_member_iff N d J L G base short z hFull
    · simp [hz]
  dsimp only [offThinPositiveOldSignedScore,offThinNativeSignedSector]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  apply congrArg (fun Q : Finset DegreeGateHostMarkedObject =>
    ∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈Q,degreeGateNativeMarkedCoefficient N d G 1 b z))
  ext z
  simpa only [Finset.mem_filter,decide_eq_true_eq,B] using (Finset.ext_iff.mp (hBank e he τ) z)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
