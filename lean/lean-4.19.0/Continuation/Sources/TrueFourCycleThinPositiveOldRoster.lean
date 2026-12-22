module

public import TrueFourCycleThinSymmetricSectorScore
public import TrueFourCycleThinEqualFocusOrientation
public import TrueFourCycleThinNestedAbsoluteBill
public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedMoment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

theorem off_thin_return_old_cutoff_iff (N d l r k J J' : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G}) :
    offNativeSelectedMarkedSector N d l r k J G base z=.returnOld ↔
      offNativeSelectedMarkedSector N d l r k J' G base z=.returnOld := by
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
    offOriginalMarkedSector offNativeExposureSector
  simp only [off_second_return_old_iff]

/-- The positive common chart has k+1 actual shared births at this
native length cell. Its old-tip tag is independent of arm cutoff. -/
def offThinPositiveOldCell (N d : ℕ) (G : Graph) (base : Offer)
    (w : OffThinForkLayout) : Finset DegreeGateHostMarkedObject :=
  let A := degreeGateNativeMarkedSector N d (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) G
  (A.attach.filter (fun z=>
      offNativeSelectedMarkedSector N d (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) 0 G base z=.returnOld)).map
    ⟨Subtype.val,Subtype.val_injective⟩

theorem off_thin_positive_old_cell_mem (N d : ℕ) (G : Graph) (base : Offer)
    (w : OffThinForkLayout) (z : DegreeGateHostMarkedObject) :
    z∈offThinPositiveOldCell N d G base w ↔
      ∃ hz : z∈degreeGateNativeMarkedSector N d (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) G,
        offNativeSelectedMarkedSector N d (w.1+1+w.2.1) (w.1+1+w.2.2) (w.1+1) 0
          G base ⟨z,hz⟩=.returnOld := by
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨a.property,(Finset.mem_filter.mp ha).2⟩
  · rintro ⟨ha,hTag⟩
    exact Finset.mem_map.mpr ⟨⟨z,ha⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hTag⟩,rfl⟩

theorem off_thin_positive_old_cell_source_selector
    (N d k a b L : ℕ) (G : Graph) (base : Offer)
    (hJ : k+1+a+b≤offShortReleaseCutoff L N) (ha : a≤L) (hb : b≤L)
    (z : DegreeGateHostMarkedObject) :
    z∈offThinPositiveOldCell N d G base (k,a,b) ↔
      ∃ shared : Bool,z∈offShortActualOldSelected N d k a b L 0 G base shared := by
  rw [off_thin_positive_old_cell_mem]
  constructor
  · rintro ⟨hz,hTag⟩
    let s := decide ((z.2.1.1[k]?).map Prod.snd=(z.2.1.2[k]?).map Prod.snd)
    have hOld := (off_thin_return_old_cutoff_iff N d (k+1+a) (k+1+b) (k+1) 0
      (2*L+1) G base ⟨z,hz⟩).mp hTag
    exact ⟨s,Finset.mem_map.mpr ⟨⟨z,hz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,Nat.zero_le _,ha,hb,hJ,hOld,rfl⟩,rfl⟩⟩
  · rintro ⟨shared,h⟩
    obtain ⟨hz,_,_,_,_,hOld,_⟩ := off_short_old_actual_selected_mem N d k a b L 0 G base shared z h
    exact ⟨hz,(off_thin_return_old_cutoff_iff N d (k+1+a) (k+1+b) (k+1) (2*L+1) 0
      G base ⟨z,hz⟩).mp hOld⟩

def offThinForkShortRetained (J L : ℕ) : Finset OffThinForkLayout :=
  (offThinForkTriangle J).filter (fun w=>w.2.1≤L ∧ w.2.2≤L)

theorem off_thin_fork_short_retained_mem (J L : ℕ) (w : OffThinForkLayout) :
    w∈offThinForkShortRetained J L ↔
      offThinForkTotal w+1≤J ∧ w.2.1≤L ∧ w.2.2≤L := by
  rcases w with ⟨k,a,b⟩
  rw [offThinForkShortRetained, Finset.mem_filter, offThinForkTriangle, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · rintro ⟨h,hshort⟩
    change k+a+b+1 ≤ J at h
    exact ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show k < J by omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show a < J by omega),
        Finset.mem_range.mpr (show b < J by omega)⟩⟩, h⟩, hshort⟩

def offThinPositiveOldBank (N d : ℕ) (G : Graph) (base : Offer)
    (W : Finset OffThinForkLayout) : Finset DegreeGateHostMarkedObject :=
  W.biUnion (offThinPositiveOldCell N d G base)

def offThinPositiveOldSignedScore (N d : ℕ) (G : Graph) (base : Offer)
    (W : Finset OffThinForkLayout) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (z∈offThinPositiveOldBank N d G base W)) true

theorem off_thin_positive_old_cell_swap (N d : ℕ) (G : Graph) (base : Offer)
    (k a b : ℕ) (z : DegreeGateHostMarkedObject)
    (hz : z∈offThinPositiveOldCell N d G base (k,a,b)) :
    offNativeSwapMarks z∈offThinPositiveOldCell N d G base (k,b,a) := by
  obtain ⟨hZ,hOld⟩ := (off_thin_positive_old_cell_mem N d G base (k,a,b) z).mp hz
  have hZ' := off_native_swap_cell_mem N d (k+1+a) (k+1+b) (k+1) G z hZ
  have hTag := off_thin_native_selected_equal_focus_reverse N d (k+1+a) (k+1+b) (k+1) 0
    G base z hZ (Or.inl hOld)
  exact (off_thin_positive_old_cell_mem N d G base (k,b,a) (offNativeSwapMarks z)).mpr
    ⟨hZ',hTag.trans hOld⟩

theorem off_thin_positive_old_signed_score_exact (N d : ℕ) (G : Graph) (base : Offer)
    (W : Finset OffThinForkLayout)
    (hW : ∀ k a b,(k,a,b)∈W → (k,b,a)∈W) :
    let T := liveProposals (physicalCompleteOffers N) G
    offThinPositiveOldSignedScore N d G base W=
      ∫ dial in (0:ℝ)..1,(1-dial)*
        ((∑ z∈offThinPositiveOldBank N d G base W,offShortReleaseActualGradient N base G z.1*
          degreeGateNativeMarkedCoefficient N d G 1 dial z)/(T.card:ℝ)) := by
  intro T
  unfold offThinPositiveOldSignedScore
  apply off_thin_original_symmetric_sector_score
  · intro z hz
    obtain ⟨w,_,ha⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hZ,_⟩ := (off_thin_positive_old_cell_mem N d G base w z).mp ha
    exact ⟨_,_,_,hZ⟩
  · intro z hz
    obtain ⟨⟨k,a,b⟩,hw,ha⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨(k,b,a),hW k a b hw,
      off_thin_positive_old_cell_swap N d G base k a b z ha⟩

theorem off_thin_fork_short_retained_swap (J L k a b : ℕ)
    (h : (k,a,b)∈offThinForkShortRetained J L) : (k,b,a)∈offThinForkShortRetained J L := by
  rw [off_thin_fork_short_retained_mem] at h ⊢
  exact ⟨by simpa [offThinForkTotal,Nat.add_right_comm] using h.1,h.2.2,h.2.1⟩

theorem off_thin_fork_long_retained_swap (J L k a b : ℕ)
    (h : (k,a,b)∈offThinForkLongRetained J L) : (k,b,a)∈offThinForkLongRetained J L := by
  rw [off_thin_fork_long_retained_mem] at h ⊢
  exact ⟨by simpa [offThinForkTotal,Nat.add_right_comm] using h.1,h.2.symm⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
