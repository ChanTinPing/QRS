module

public import TrueFourCycleThinEmptyShortMoment
public import TrueFourCycleThinEqualFocusOrientation
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

abbrev OffThinEmptyShortLayout (L : ℕ) := Fin (L+1)×Fin (L+1)

def offThinEmptyShortBank (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) :=
  ((Finset.univ : Finset (OffThinEmptyShortLayout L)).filter
    (fun p=>p.1.val+p.2.val≤J)).biUnion (fun p=>offThinEmptyCell N d p.1.val p.2.val G base old)

def offThinEmptyShortScore (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide (z∈offThinEmptyShortBank N d J L G base old)) true

def offThinEmptyShortBill (L N i : ℕ) : ℝ :=
  ∑ p : OffThinEmptyShortLayout L,
    (offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
      ((2*offShortTrueRootForkCoeffScale p.1.val p.2.val)*offShortOldStoppedWidth L p.1.val p.2.val N i)

private theorem off_thin_empty_short_native
    (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) :
    ∀ z∈offThinEmptyShortBank N d J L G base old,
      ∃ l r k,z∈degreeGateNativeMarkedSector N d l r k G := by
  intro z hz
  obtain ⟨p,_,hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hn,_⟩ := (off_thin_empty_cell_mem N d p.1.val p.2.val G base old z).mp hz'
  exact ⟨p.1.val,p.2.val,0,hn⟩

private theorem off_thin_empty_short_swap
    (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) :
    ∀ z∈offThinEmptyShortBank N d J L G base old,offNativeSwapMarks z∈offThinEmptyShortBank N d J L G base old := by
  intro z hz
  obtain ⟨⟨a,b⟩,hp,h⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a.val b.val G base old z).mp h
  have hZ' := off_native_swap_cell_mem N d a.val b.val 0 G z hZ
  have hm : a.val+b.val≤J := (Finset.mem_filter.mp hp).2
  have hKeep : (b,a)∈(Finset.univ : Finset (OffThinEmptyShortLayout L)).filter
      (fun p=>p.1.val+p.2.val≤J) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp; omega⟩
  refine Finset.mem_biUnion.mpr ⟨(b,a),hKeep,(off_thin_empty_cell_mem N d b.val a.val G base old _).mpr
    ⟨hZ',?_⟩⟩
  have h := off_thin_native_selected_equal_focus_reverse N d a.val b.val 0 (a.val+b.val+1)
    G base z hZ (show _ from by cases old <;> simp_all)
  rw [Nat.add_comm b.val a.val]
  exact h.trans hTag

theorem off_thin_empty_cell_coords
    (N d a b : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hZ : z∈degreeGateNativeMarkedSector N d a b 0 G) :
    z.2.1.1.length=a ∧ z.2.1.2.length=b ∧ longInjectiveCommonCount z=0 := by
  obtain ⟨_,_,hl,hr,hK⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hZ
  exact ⟨hl,hr,longInjective_common_count_unique _ _ hK⟩

/-- Original tags and the original ordered arm rectangle, at the
same native depth and the actual retained total. -/
theorem off_thin_empty_short_original_membership
    (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinEmptyShortBank N d J L G base old ↔
      offThinOriginalMarkTag N d L G base z=(if old then .returnOld else .returnShort) ∧
        longInjectiveCommonCount z=0 ∧ z.2.1.1.length+z.2.1.2.length≤J ∧ longInjectiveRawRect L z := by
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left hNative]
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hp,hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a.val b.val G base old z).mp hz'
    obtain ⟨hL,hR,hK⟩ := off_thin_empty_cell_coords N d a.val b.val G z hZ
    have ha : a.val≤L := by have := a.isLt; omega
    have hb : b.val≤L := by have := b.isLt; omega
    have hRct : longInjectiveRawRect L z := by simpa [longInjectiveRawRect,hL,hR,hK] using And.intro ha hb
    have hCut : offThinRectangleCutoff L z=a.val+b.val+1 := by simp [offThinRectangleCutoff,hL,hR,hK,ha,hb]
    refine ⟨?_,hK,by simpa only [hL,hR] using (Finset.mem_filter.mp hp).2,hRct⟩
    rw [hCut,←off_thin_native_selected_sector_at_coordinates N d a.val b.val 0
      (a.val+b.val+1) G base z hZ hNative]
    exact hTag
  · rintro ⟨hTag,hK,hClip,hRect⟩
    let a := z.2.1.1.length
    let b := z.2.1.2.length
    have hAB : a≤L ∧ b≤L := by simpa [longInjectiveRawRect,hK,a,b] using hRect
    have hZ : z∈degreeGateNativeMarkedSector N d a b 0 G := by simpa only [hK,a,b] using hNative
    have hCut : offThinRectangleCutoff L z=a+b+1 := by
      simp only [offThinRectangleCutoff,hK,Nat.sub_zero]
      exact ite_eq_left hAB
    have hT := hTag
    rw [hCut,←off_thin_native_selected_sector_at_coordinates N d a b 0 (a+b+1) G base z hZ hNative] at hT
    refine Finset.mem_biUnion.mpr ⟨(⟨a,by omega⟩,⟨b,by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hClip⟩,?_⟩
    exact (off_thin_empty_cell_mem N d a b G base old z).mpr ⟨hZ,hT⟩

/-- The ordered-pair factor is consumed exactly on the selected
host before the absolute integrated bill is taken. -/
theorem off_thin_empty_short_score_exact
    (N d J L : ℕ) (G : Graph) (base : Offer) (old : Bool) :
    offThinEmptyShortScore N d J L G base old=∫ b in (0:ℝ)..1,(1-b)*
      ((∑ z∈offThinEmptyShortBank N d J L G base old,
        offShortReleaseActualGradient N base G z.1*degreeGateNativeMarkedCoefficient N d G 1 b z)/
        ((liveProposals (physicalCompleteOffers N) G).card:ℝ)) :=
  off_thin_original_symmetric_sector_score N d G base _
    (off_thin_empty_short_native N d J L G base old) (off_thin_empty_short_swap N d J L G base old)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
