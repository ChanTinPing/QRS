module

public import TrueFourCycleLongInjectiveFullZeroFourCells
public import TrueFourCycleIndependentOffNativeTrueLongRootForkRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_original_fullZero_reindex
    (N d k : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hEq : longInjectiveCommonCount z=k)
    (hs : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G)
    (hk : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length k G) :
    longInjectiveOriginalFullZeroAt N d G base z hs ↔
    let T := liveProposals (physicalCompleteOffers N) G
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hT := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    let K := offNativeSelectedMarkLift N d z.2.1.1.length z.2.1.2.length k G base z hk
    let U := offShortFormalPairSupport C hT K.t K.u K.ht K.hu
    Set.InjOn C.φ (↑U : Set ℕ) := by
  subst k
  rfl

/-- Cavity's native empty carrier is ordered. Intersecting with the
one physical list here is intentional; one must not charge the
ordered price twice when inserting it into the real curvature. -/
theorem longInjective_original_fullZero_empty_iff
    (N d : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) :
    z∈longInjectiveOriginalFullZeroBank N d G base e τ he ∧ longInjectiveCommonCount z=0 ↔
      z∈longInjectiveOriginalRootMarkBank N d G e τ ∧
      z∈offNativeTrueRootForkAnyLength N d z.2.1.1.length z.2.1.2.length G base := by
  classical
  constructor
  · rintro ⟨hz,h0⟩
    obtain ⟨hm,hNN,hZero⟩ := (longInjective_original_fullZero_read N d G base e τ he z).mp hz
    have H := longInjective_original_root_mark_native_sector N d G e τ he z hm
    have hN : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length 0 G := by rwa [h0] at H
    exact ⟨hm,mem_map.mpr ⟨⟨z,hN⟩,mem_filter.mpr ⟨mem_attach _ _,le_max_left _ _,
      le_max_right _ _,hNN,
      (longInjective_original_fullZero_reindex N d 0 G base z h0
        (longInjective_original_root_mark_native_sector N d G e τ he z hm) hN).mp hZero⟩,rfl⟩⟩
  · rintro ⟨hm,hE⟩
    have hRead := off_short_true_root_fork_roster_literal N d
      (max z.2.1.1.length z.2.1.2.length) z.2.1.1.length z.2.1.2.length G base z hE
    have h0 : longInjectiveCommonCount z=0 :=
      (longInjective_common_count_zero_iff _ _).mpr (hRead.2.2.2.2.2.2.2 0)
    obtain ⟨⟨w,hW⟩,hw,hz⟩ := mem_map.mp hE
    change w=z at hz
    subst w
    obtain ⟨_,_,hNN,hZero⟩ := (mem_filter.mp hw).2
    refine ⟨(longInjective_original_fullZero_read N d G base e τ he z).mpr ⟨hm,hNN,?_⟩,h0⟩
    exact (longInjective_original_fullZero_reindex N d 0 G base z h0
      (longInjective_original_root_mark_native_sector N d G e τ he z hm) hW).mpr hZero

theorem longInjective_original_empty_short_exact
    (N d L : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) :
    z∈longInjectiveZeroCellSet L (longInjectiveOriginalFullZeroBank N d G base e τ he) .emptyShort ↔
      z∈longInjectiveOriginalRootMarkBank N d G e τ ∧
      z∈offShortTrueRootForkRoster N d L z.2.1.1.length z.2.1.2.length G base := by
  classical
  simp only [longInjectiveZeroCellSet,mem_filter,longInjective_zero_empty_short_iff]
  constructor
  · rintro ⟨hz,h0,hRect⟩
    obtain ⟨hm,hRoot⟩ := (longInjective_original_fullZero_empty_iff N d G base e τ he z).mp ⟨hz,h0⟩
    have hS := (longInjective_raw_rect_native_empty L z
      ((longInjective_common_count_zero_iff _ _).mp h0)).mp hRect
    have E := (off_native_true_root_fork_split N d L z.2.1.1.length z.2.1.2.length G base).2
    rw [←E,Finset.mem_union] at hRoot
    refine ⟨hm,hRoot.elim id ?_⟩
    have hOut : ¬(L<z.2.1.1.length ∨ L<z.2.1.2.length) := by omega
    simp [offNativeTrueLongRootForkRoster,hOut]
  · rintro ⟨hm,hRoot⟩
    have E := (off_native_true_root_fork_split N d L z.2.1.1.length z.2.1.2.length G base).2
    have hAny : z∈offNativeTrueRootForkAnyLength N d z.2.1.1.length z.2.1.2.length G base := by
      rw [←E]
      exact mem_union_left _ hRoot
    obtain ⟨hz,h0⟩ := (longInjective_original_fullZero_empty_iff N d G base e τ he z).mpr ⟨hm,hAny⟩
    obtain ⟨_,hw,_⟩ := mem_map.mp hRoot
    have h := (mem_filter.mp hw).2
    exact ⟨hz,h0,(longInjective_raw_rect_native_empty L _
      ((longInjective_common_count_zero_iff _ _).mp h0)).mpr ⟨h.1,h.2.1⟩⟩

theorem longInjective_original_empty_long_exact
    (N d L : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) :
    z∈longInjectiveZeroCellSet L (longInjectiveOriginalFullZeroBank N d G base e τ he) .emptyLong ↔
      z∈longInjectiveOriginalRootMarkBank N d G e τ ∧
      z∈offNativeTrueLongRootForkRoster N d L z.2.1.1.length z.2.1.2.length G base := by
  classical
  simp only [longInjectiveZeroCellSet,mem_filter,longInjective_zero_empty_long_iff]
  constructor
  · rintro ⟨hz,h0,hRect⟩
    obtain ⟨hm,hRoot⟩ := (longInjective_original_fullZero_empty_iff N d G base e τ he z).mp ⟨hz,h0⟩
    have hOut : L<z.2.1.1.length ∨ L<z.2.1.2.length := by
      have H := longInjective_raw_rect_native_empty L z ((longInjective_common_count_zero_iff _ _).mp h0)
      by_contra hBad
      exact hRect (H.mpr (by omega))
    exact ⟨hm,by simpa only [offNativeTrueLongRootForkRoster,ite_eq_left hOut] using hRoot⟩
  · rintro ⟨hm,hRoot⟩
    by_cases hOut : L<z.2.1.1.length ∨ L<z.2.1.2.length
    · rw [offNativeTrueLongRootForkRoster,ite_eq_left hOut] at hRoot
      obtain ⟨hz,h0⟩ := (longInjective_original_fullZero_empty_iff N d G base e τ he z).mpr ⟨hm,hRoot⟩
      exact ⟨hz,h0,by
        intro H
        have H := (longInjective_raw_rect_native_empty L z ((longInjective_common_count_zero_iff _ _).mp h0)).mp H
        omega⟩
    · simp [offNativeTrueLongRootForkRoster,hOut] at hRoot
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
