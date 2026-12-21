module

public import TrueFourCycleThinOriginalCellPayment
public import TrueFourCycleThinSharedDirtyOwners
public import TrueFourCycleThinDisjointReadout
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinRepeatedRoster (shared equal : Bool) (N d l r k : ℕ)
    (G : Graph) (base : Offer) : Finset DegreeGateHostMarkedObject :=
  if shared then
    if equal then offNativeMultiEqualActualRoster N d l r k G base
    else offNativeSharedUnequalActualRoster N d l r k G base
  else offNativeMultiDisjointActualRoster equal N d l r k G base

def offThinRepeatedSelect (shared equal : Bool) (N d : ℕ)
    (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject) : Prop :=
  z∈offThinRepeatedRoster shared equal N d z.2.1.1.length z.2.1.2.length
    (longInjectiveCommonCount z) G base

def offThinRepeatedWidth (shared equal : Bool) (L N i : ℕ) : ℝ :=
  if shared then
    if equal then 64*((offShortReleaseCutoff L N:ℝ)+2)^3*offNativeNestedLeftStoppedWidth L N i
    else (4:ℝ)*offNativeNestedLeftStoppedWidth L N i
  else offNativeMultiDisjointWidth L N i

def offThinRepeatedMin (shared : Bool) : ℕ := if shared then 1 else 2

private theorem off_thin_Icc_one (J : ℕ) : Icc 1 J=(range (J+1)).erase 0 := by
  ext u
  simp only [mem_Icc,mem_erase,mem_range]
  omega

private theorem off_thin_Icc_two (J : ℕ) : Icc 2 J=(range (J+1)).filter (fun u=>2≤u) := by
  ext u
  simp only [mem_Icc,mem_filter,mem_range]
  omega

private theorem off_thin_repeated_stopped_width
    (shared equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>offThinOriginalCellAtomMass N d (offThinRepeatedMin shared) (offShortReleaseCutoff L N) G b
          (fun u k a=>offThinRepeatedRoster shared equal N d (k+a) (k+(u-k-a)) k G base))
        i 0 (physicalCompleteGraph N)≤offThinRepeatedWidth shared equal L N i := by
  have hUse (A : ℕ→ℕ→ℕ→Graph→ℝ→ℝ) (W : ℕ→ℕ→ℝ)
      (h : ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
        ∀ d≥D+offShortReleaseCutoff L N+1,∀ b∈Set.Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
          (fun G=>A N d L G b) i 0 (physicalCompleteGraph N)≤W N i) :
      ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,∀ b∈Set.Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
          (fun G=>A N d L G b) i 0 (physicalCompleteGraph N)≤W N i := by
    filter_upwards [h] with N hN
    intro i hi
    obtain ⟨D,hD⟩ := hN i (mem_Ico.mp hi).2.le
    exact ⟨D+offShortReleaseCutoff L N+1,hD⟩
  cases shared
  · simp only [offThinOriginalCellAtomMass,show offThinRepeatedMin false=2 from rfl,off_thin_Icc_two]
    exact hUse (fun N d L G=>offNativeMultiDisjointStoppedScore equal N d L base G) (offNativeMultiDisjointWidth L)
        (off_native_multi_disjoint_actual_stopped_all equal L base)
  · simp only [offThinOriginalCellAtomMass,show offThinRepeatedMin true=1 from rfl,off_thin_Icc_one]
    cases equal
    · exact hUse (fun N d L G=>offNativeSharedUnequalStoppedScore N d L base G)
          (fun N i=>(4:ℝ)*offNativeNestedLeftStoppedWidth L N i)
          (off_native_shared_unequal_actual_stopped_all L base)
    · exact hUse (fun N d L G=>offNativeMultiEqualStoppedScore N d L base G)
          (fun N i=>64*((offShortReleaseCutoff L N:ℝ)+2)^3*offNativeNestedLeftStoppedWidth L N i)
          (off_native_multi_equal_actual_stopped_all L base)

/-- The stopped prices apply to the original one-orientation
repeated rosters on the shared depth and the actual accepted guard. -/
theorem off_thin_original_repeated_annealed
    (shared equal : Bool) (r L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>
        |offThinNativeSignedSector N d G base (fun z=>decide (
          offThinRepeatedSelect shared equal N d G base z ∧
          offThinRepeatedMin shared≤degreeGateNativePositiveCount N d G z ∧
          degreeGateNativePositiveCount N d G z≤longInjectiveMiddleLogCut N 10)) true|)
        ≤ (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
          offThinRepeatedWidth shared equal L N i := by
  refine off_thin_original_retained_cells_annealed r L (offThinRepeatedMin shared) base
    (fun N d G=>offThinRepeatedSelect shared equal N d G base)
    (fun N d G u k a=>offThinRepeatedRoster shared equal N d (k+a) (k+(u-k-a)) k G base)
    (offThinRepeatedWidth shared equal L) ?_ (off_thin_repeated_stopped_width shared equal L base)
  intro N d G _ u _ k _ a _ z hz
  have hN := (mem_inter.mp (mem_filter.mp hz).1).1
  have hP : offThinRepeatedSelect shared equal N d G base z := (mem_filter.mp hz).2
  obtain ⟨_,_,hl,hr,hC⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hN
  unfold offThinRepeatedSelect at hP
  have hK : longInjectiveCommonCount z=k := longInjective_common_count_unique _ _ hC
  simpa only [hl,hr,hK] using hP

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
