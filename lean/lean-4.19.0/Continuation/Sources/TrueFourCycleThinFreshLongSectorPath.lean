module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinPositiveFreshCoverage
public import TrueFourCycleThinPositiveFreshAnnealed
public import TrueFourCycleThinEmptyFreshLongAnnealed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_zero_fresh_original_tag_at
    (N d L a b : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G)
    (hZ : z∈degreeGateNativeMarkedSector N d a b 0 G) :
    offThinOriginalMarkTag N d L G base z=.returnLong ↔
      offNativeSelectedMarkedSector N d a b 0 (a+b+1) G base ⟨z,hZ⟩=.returnShort ∧ (L<a ∨ L<b) := by
  obtain ⟨hL,hR,h0⟩ := off_thin_empty_cell_coords N d a b G z hZ
  have hS : z.1.1≤z.1.2 := by
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨u,v⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
  let M := offNativeSelectedMarkLift N d z.2.1.1.length z.2.1.2.length
    (longInjectiveCommonCount z) G base z hNative
  unfold offThinOriginalMarkTag
  dsimp only
  rw [dite_eq_left hNative,off_thin_native_selected_sector_at_coordinates N d a b 0 (a+b+1) G base z hZ hNative]
  change M.sector M.third (longInjectiveCommonCount z) (offThinRectangleCutoff L z)=.returnLong ↔
    M.sector M.third (longInjectiveCommonCount z) (a+b+1)=.returnShort ∧ (L<a ∨ L<b)
  rw [off_thin_native_mark_sector_readout M hS L,off_thin_native_mark_sector_readout_at M hS (a+b+1),
    off_first_return_long_iff,off_first_return_short_iff]
  simp only [h0,hL,hR,Nat.sub_zero]
  by_cases h : a≤L ∧ b≤L
  · have hOutside : ¬(L<a ∨ L<b) := by omega
    simp [h,hOutside]
  · have hOutside : L<a ∨ L<b := by omega
    simp [h,hOutside]

theorem off_thin_native_empty_fresh_long_retained_iff
    (N d J L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (hNative : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinEmptyFreshLongBank N d J L G base ↔
      offThinOriginalMarkTag N d L G base z=.returnLong ∧ longInjectiveCommonCount z=0 ∧
        degreeGateNativePositiveCount N d G z≤J := by
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hL,hF⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hJ,hOut⟩ := (off_thin_empty_old_long_lengths_mem J L (a,b)).mp hL
    obtain ⟨hZ,hTag⟩ := (off_thin_empty_cell_mem N d a b G base false z).mp hF
    obtain ⟨_,_,hK⟩ := off_thin_empty_cell_coords N d a b G z hZ
    refine ⟨(off_thin_zero_fresh_original_tag_at N d L a b G base z hNative hZ).mpr ⟨hTag,hOut⟩,hK,?_⟩
    rw [off_thin_native_cell_positive_count N d a b 0 G z hZ, Nat.sub_zero]
    exact hJ
  · rintro ⟨hTag,hK,hJ⟩
    let a := z.2.1.1.length
    let b := z.2.1.2.length
    have hZ : z∈degreeGateNativeMarkedSector N d a b 0 G := by simpa only [hK,a,b] using hNative
    obtain ⟨hSel,hOut⟩ := (off_thin_zero_fresh_original_tag_at N d L a b G base z hNative hZ).mp hTag
    rw [off_thin_native_cell_positive_count N d a b 0 G z hZ,Nat.sub_zero] at hJ
    exact Finset.mem_biUnion.mpr ⟨(a,b),(off_thin_empty_old_long_lengths_mem J L (a,b)).mpr ⟨hJ,hOut⟩,
      (off_thin_empty_cell_mem N d a b G base false z).mpr ⟨hZ,hSel⟩⟩

/-- The two independently paid long fresh cells partition the
original retained `.returnLong` score on the actual host. -/
theorem off_thin_actual_fresh_long_host_split
    (N d L : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base .returnLong=
      offThinPositiveFreshNativeScore N d (longInjectiveMiddleLogCut N 10) L G base+
      offThinEmptyFreshLongScore N d (longInjectiveMiddleLogCut N 10) L G base := by
  let J := longInjectiveMiddleLogCut N 10
  let P (p : Bool) (z : DegreeGateHostMarkedObject) :=
    if p then z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2
    else z∈offThinEmptyFreshLongBank N d J L G base
  have hSum := off_thin_original_bank_score_partition (I:=Bool) N d G base
    (offThinRetainedSectorSelect N d L G base .returnLong) P
  have hAtlas (z : DegreeGateHostMarkedObject) (hz : z∈offThinOriginalBank N d G) (p : Bool) :
      P p z ↔ offThinRetainedSectorSelect N d L G base .returnLong z ∧
        decide (0<longInjectiveCommonCount z)=p := by
    have H := off_thin_original_bank_native N d G hG z hz
    unfold offThinRetainedSectorSelect
    cases p
    · change z∈offThinEmptyFreshLongBank N d J L G base ↔ _
      rw [off_thin_native_empty_fresh_long_retained_iff N d J L G base z H]
      constructor
      · rintro ⟨ht,hk,hs⟩
        exact ⟨⟨hs,ht⟩,by simp [hk]⟩
      · rintro ⟨⟨hs,ht⟩,hk⟩
        exact ⟨ht,Nat.eq_zero_of_not_pos (of_decide_eq_false hk),hs⟩
    · change z∈offThinPositiveFreshOriginalAtType N d J L G base z.1 z.2.2 ↔ _
      rw [off_thin_native_positive_fresh_retained_iff N d J L G base z H]
      constructor
      · rintro ⟨ht,hk,hs⟩
        exact ⟨⟨hs,ht⟩,decide_eq_true hk⟩
      · rintro ⟨⟨hs,ht⟩,hk⟩
        exact ⟨ht,of_decide_eq_true hk,hs⟩
  have h := hSum (fun z hz=>by
    constructor
    · intro hK
      refine ⟨decide (0<longInjectiveCommonCount z),(hAtlas z hz _).mpr ⟨hK,rfl⟩,?_⟩
      exact fun p hp=>((hAtlas z hz p).mp hp).2.symm
    · exact fun p hp=>((hAtlas z hz p).mp hp).1)
  rw [Fintype.sum_bool] at h
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · unfold offThinPositiveFreshNativeScore
    apply congrArg (fun tag : DegreeGateHostMarkedObject→Bool=>offThinNativeSignedSector N d G base tag true)
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,P,ite_true,J]
  · unfold offThinEmptyFreshLongScore
    apply congrArg (fun tag : DegreeGateHostMarkedObject→Bool=>offThinNativeSignedSector N d G base tag true)
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,P,Bool.false_eq_true,ite_false,J]

theorem off_thin_actual_fresh_long_abs_annealed (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinRetainedSectorHost N d L G base .returnLong|)≤B N i) ∧
      Tendsto (fun n=>(∑ i∈ordinaryThinBand n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨Lpos,hA⟩ := off_thin_positive_fresh_actual_abs_annealed r base
  obtain ⟨L₀,hE⟩ := off_thin_empty_fresh_long_actual_abs_annealed r base
  refine ⟨max Lpos L₀,?_⟩
  intro L hL
  obtain ⟨A,X,hA,hX⟩ := hA L ((le_max_left _ _).trans hL)
  obtain ⟨E,Y,hE,hY⟩ := hE L ((le_max_right _ _).trans hL)
  let D (n i : ℕ) := max (A n i) (E n i)
  let B (n i : ℕ) := X n i+Y n i
  have hSum : Tendsto (fun n=>(∑ i∈ordinaryThinBand n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    simpa only [B,sum_add_distrib,add_div,add_zero] using hX.add hY
  refine ⟨D,B,?_,hSum⟩
  filter_upwards [hA,hE] with N hA hE
  intro i hi d hd
  let J := longInjectiveMiddleLogCut N 10
  let f (G : Graph) := |offThinPositiveFreshNativeScore N d J L G base|
  let g (G : Graph) := |offThinEmptyFreshLongScore N d J L G base|
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
    _ (fun G=>f G+g G) i 0 (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    rw [off_thin_actual_fresh_long_host_split N d L G base hg.1.2.2]
    exact abs_add_le _ _
  · rw [degree_gate_guarded_mean_add]
    exact add_le_add (hA i hi d ((le_max_left _ _).trans hd))
      (hE i hi d ((le_max_right _ _).trans hd))

/-- Sum the absolute expected per-host bills on the same prefix law. -/
theorem off_thin_actual_fresh_long_sector_path (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,
      ∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
        OffThinRetainedSectorPathSmall r L base depth .returnLong := by
  obtain ⟨L₀,h⟩ := off_thin_actual_fresh_long_abs_annealed r base
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨D,B,hD,hB⟩ := h L hL
  refine ⟨D,?_⟩
  intro d hd ε hε
  refine off_thin_joint_path_tail_of_host_means r
    (fun N i G=>offThinRetainedSectorHost N (d N i) L G base .returnLong) B ?_ hB ε hε
  filter_upwards [hD] with N hD
  exact fun i hi=>hD i hi (d N i) (hd N i)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
