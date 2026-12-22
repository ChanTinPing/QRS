module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinPositiveLongWindow
public import TrueFourCycleThinPositiveShortCoverage
public import TrueFourCycleThinEmptyShortPayment
public import TrueFourCycleThinSelectedTailWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinFullZeroCell (short positive : Bool) : LongInjectiveZeroCell :=
  if positive then (if short then .positiveShort else .positiveLong)
  else (if short then .emptyShort else .emptyLong)

def offThinFullZeroRetainedHost (N d L : ℕ) (G : Graph) (base : Offer) (c : LongInjectiveZeroCell) : ℝ :=
  offThinNativeSignedSector N d G base (fun z=>decide
    (offThinNativeFullZeroCellSelection N d L (longInjectiveMiddleLogCut N 10) G base c z)) true

theorem off_thin_actual_injective_host_split
    (short : Bool) (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base (if short then .injectiveShort else .injectiveLong)=
      offThinFullZeroRetainedHost N d L G base (offThinFullZeroCell short true)+
      offThinFullZeroRetainedHost N d L G base (offThinFullZeroCell short false) := by
  unfold offThinRetainedSectorHost offThinFullZeroRetainedHost
  rw [←Fintype.sum_bool (fun p=>offThinNativeSignedSector N d G base (fun z=>decide
    (offThinNativeFullZeroCellSelection N d L (longInjectiveMiddleLogCut N 10) G base
      (offThinFullZeroCell short p) z)) true)]
  apply off_thin_original_bank_score_partition
  intro z hz
  let h := off_thin_original_bank_native N d G hG z hz
  let J := longInjectiveMiddleLogCut N 10
  have hP (p : Bool) : offThinNativeFullZeroCellSelection N d L J G base (offThinFullZeroCell short p) z ↔
      offThinRetainedSectorSelect N d L G base (if short then .injectiveShort else .injectiveLong) z ∧
        decide (0<longInjectiveCommonCount z)=p := by
    have hRead := off_thin_full_zero_select_readout N d L J G base hG (offThinFullZeroCell short p) z hz
    dsimp only at hRead
    rw [hRead]
    unfold offThinRetainedSectorSelect
    rw [off_thin_original_full_zero_short_long_iff short N d L G base z h]
    cases short <;> cases p <;>
      simp only [offThinFullZeroCell,Bool.false_eq_true,ite_false,ite_true,
        longInjective_zero_positive_short_iff,longInjective_zero_positive_long_iff,
        longInjective_zero_empty_short_iff,longInjective_zero_empty_long_iff,
        decide_eq_false_iff_not,decide_eq_true_eq,not_lt,Nat.le_zero] <;>
      simp only [and_assoc,and_left_comm,and_comm] <;> rfl
  constructor
  · intro hK
    refine ⟨decide (0<longInjectiveCommonCount z), (hP _).mpr ⟨hK,rfl⟩,?_⟩
    exact fun p hp=>((hP p).mp hp).2.symm
  · exact fun p hp=>((hP p).mp hp).1

private theorem off_thin_positive_short_post_cut_split
    (N d L : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (hJd : offShortReleaseCutoff L N≤2*d)
    (hCut : longInjectiveMiddleLogCut N 10≤offShortReleaseCutoff L N) :
    offThinPositiveShortHost L N d G base=
      offThinFullZeroRetainedHost N d L G base .positiveShort+
        offThinNativeSignedSector N d G base (fun z=>decide (offThinNativeSelectedAbove N d
          (longInjectiveMiddleLogCut N 10) G
          (fun z=>offThinPositiveShortSelect N d L G base z ∧
            degreeGateNativePositiveCount N d G z≤offShortReleaseCutoff L N) z)) true := by
  let J := longInjectiveMiddleLogCut N 10
  let A (z : DegreeGateHostMarkedObject) := offThinPositiveShortSelect N d L G base z ∧
    degreeGateNativePositiveCount N d G z≤offShortReleaseCutoff L N
  let R (z : DegreeGateHostMarkedObject) := A z ∧ degreeGateNativePositiveCount N d G z≤J
  let S (z : DegreeGateHostMarkedObject) := offThinNativeSelectedAbove N d J G A z
  have hMain : offThinPositiveShortHost L N d G base=
      offThinNativeSignedSector N d G base (fun z=>@decide (A z) (Classical.propDecidable _)) true := by
    rw [off_thin_original_bank_score]
    unfold offThinPositiveShortHost
    have hRoster : offShortActualAllRootRoster N d 0 L (offShortReleaseCutoff L N) G base=
        @Finset.filter _ A (fun _=>Classical.propDecidable _) (offThinOriginalBank N d G) := by
      rw [off_thin_positive_short_global_bank_eq N d L _ G base hG hJd]
      ext z
      simp only [mem_filter,A]
    rw [hRoster]
  have hRet : offThinFullZeroRetainedHost N d L G base .positiveShort=
      offThinNativeSignedSector N d G base (fun z=>@decide (R z) (Classical.propDecidable _)) true := by
    unfold offThinFullZeroRetainedHost
    apply off_thin_original_bank_score_congr
    intro z hz
    have hRead := off_thin_full_zero_select_readout N d L J G base hG .positiveShort z hz
    dsimp only at hRead
    rw [hRead]
    let h := off_thin_original_bank_native N d G hG z hz
    have hZ :
        offThinPositiveShortSelect N d L G base z ↔
          longInjectiveOriginalFullZeroAt N d G base z h ∧
          offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2 ∧ longInjectiveZeroCell L z=.positiveShort :=
      ⟨fun ⟨_,H⟩=>H,fun H=>⟨h,H⟩⟩
    simp only [R,A,hZ]
    have hU : degreeGateNativePositiveCount N d G z≤J→
        degreeGateNativePositiveCount N d G z≤offShortReleaseCutoff L N := fun H=>H.trans hCut
    constructor
    · rintro ⟨hNN,hZero,hCell,hJ⟩
      exact ⟨⟨⟨hZero,hNN,hCell⟩,hU hJ⟩,hJ⟩
    · rintro ⟨⟨⟨hZero,hNN,hCell⟩,_⟩,hJ⟩
      exact ⟨hNN,hZero,hCell,hJ⟩
  let P (p : Bool) := if p then R else S
  have hAtlas (z : DegreeGateHostMarkedObject) (_hz : z∈offThinOriginalBank N d G) :
      (A z → ∃! p,P p z) ∧ (∀ p,P p z→A z) := by
    constructor
    · intro hA
      by_cases hJ : degreeGateNativePositiveCount N d G z≤J
      · refine ⟨true,⟨hA,hJ⟩,?_⟩
        intro p hp
        cases p
        · exact False.elim ((not_lt_of_ge hJ) (show S z from hp).2)
        · rfl
      · refine ⟨false,⟨hA,lt_of_not_ge hJ⟩,?_⟩
        intro p hp
        cases p
        · rfl
        · exact False.elim (hJ (show R z from hp).2)
    · intro p hp
      cases p
      · exact (show S z from hp).1
      · exact (show R z from hp).1
  rw [hMain,hRet]
  have H := off_thin_original_bank_score_partition (I:=Bool) N d G base A P hAtlas
  rw [Fintype.sum_bool] at H
  exact H

theorem off_thin_actual_positive_short_retained_path (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinJointTail r (offThinHostScorePath
        (fun n i G=>offThinFullZeroRetainedHost n (depth n i) L G base .positiveShort)) := by
  obtain ⟨q,D,hShort,hRoom,hTail⟩ :=
    off_thin_actual_selected_tail_path_abs r L base (offShortReleaseDepth L)
  refine ⟨D,?_⟩
  intro depth hDepth
  let F (n i : ℕ) (G : Graph) := offThinPositiveShortHost L n (depth n i) G base
  let R (n i : ℕ) (G : Graph) := offThinFullZeroRetainedHost n (depth n i) L G base .positiveShort
  have hD (N i : ℕ) : offShortReleaseDepth L N i≤depth N i := (hShort N i).trans (hDepth N i)
  obtain ⟨hLocal,hSum⟩ := off_thin_positive_short_host_annealed r L base depth hD
  apply off_thin_joint_tail_add_approx r (offThinHostScorePath F) (fun _ _=>0) (offThinHostScorePath R)
    (fun ε hε=>off_thin_joint_path_tail_of_host_means r F (offShortReleaseFixedPrice 0 L) hLocal hSum ε hε)
    (off_thin_joint_tail_zero r)
  intro η hη
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hSmall := ((tendsto_rpow_neg_atTop (show (0:ℝ)<4 by norm_num)).comp hCast).const_mul (97:ℝ)
  simp only [mul_zero] at hSmall
  filter_upwards [hTail,off_thin_native_log_cut_le_old L,
    hSmall.eventually (eventually_le_nhds hη),eventually_ge_atTop (1:ℕ)] with N hTail hCut hSmall hN
  intro w hw
  let P (i : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) :=
    offThinPositiveShortSelect N (depth N i) L G base z ∧
      degreeGateNativePositiveCount N (depth N i) G z≤offShortReleaseCutoff L N
  let X := offThinNativeSelectedTailPath N (depth N) base P w
  have hExact : offThinHostScorePath F N w=offThinHostScorePath R N w+X := by
    unfold offThinHostScorePath X offThinNativeSelectedTailPath
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    have hG : offLongRootJointGuard r N i G := by
      simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
        longInjective_accepted_stage_good (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w hw i (mem_Ico.mp hi).2.le
    have hJd : offShortReleaseCutoff L N≤2*depth N i := by
      have hd := hD N i
      unfold offShortReleaseDepth at hd
      omega
    exact off_thin_positive_short_post_cut_split N (depth N i) L G base hG.1.2.2 hJd hCut
  have hX : |X|≤97*(N:ℝ)^(-4:ℝ) := hTail (depth N) (hDepth N) P w hw
  have hBig : 1≤(N:ℝ)^(3/2:ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  rw [add_zero,hExact,show offThinHostScorePath R N w-(offThinHostScorePath R N w+X)= -X by ring,abs_neg]
  exact (hX.trans hSmall).trans (le_mul_of_one_le_right hη.le hBig)

private theorem off_thin_empty_short_host_exact (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) (hL : 2*L≤longInjectiveMiddleLogCut N 10) :
    offThinFullZeroRetainedHost N d L G base .emptyShort=
      ∑ p : Fin (L+1)×Fin (L+1),offThinNativeSignedSector N d G base
        (fun z=>decide (z∈offShortTrueRootForkRoster N d L p.1.val p.2.val G base)) true := by
  unfold offThinFullZeroRetainedHost
  let P (p : Fin (L+1)×Fin (L+1)) (z : DegreeGateHostMarkedObject) :=
    z∈offShortTrueRootForkRoster N d L p.1.val p.2.val G base
  refine (off_thin_original_bank_score_partition N d G base
    (offThinNativeFullZeroCellSelection N d L (longInjectiveMiddleLogCut N 10) G base .emptyShort)
    P ?_).trans ?_
  · intro z hz
    let l := z.2.1.1.length
    let r := z.2.1.2.length
    have h := off_thin_original_bank_native N d G hG z hz
    obtain ⟨he,_,hZ⟩ := (off_thin_original_bank_mem N d G z).mp hz
    have he' : z.1∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G) :=
      mem_filter.mpr ⟨List.mem_toFinset.mpr (hG.subset (List.mem_toFinset.mp he)),List.mem_toFinset.mp he⟩
    have hRead := off_thin_full_zero_select_readout N d L (longInjectiveMiddleLogCut N 10) G base hG .emptyShort z hz
    have hRoot := off_thin_original_empty_short_iff N d L G base z.2.2 z.1 he' z hZ
    constructor
    · intro hCell
      obtain ⟨hNN,hZero,hC,_⟩ := hRead.mp hCell
      obtain ⟨h0,hRect⟩ := (longInjective_zero_empty_short_iff L z).mp hC
      obtain ⟨hl,hr⟩ := (longInjective_raw_rect_native_empty L z
        ((longInjective_common_count_zero_iff _ _).mp h0)).mp hRect
      refine ⟨(⟨l,Nat.lt_succ_of_le hl⟩,⟨r,Nat.lt_succ_of_le hr⟩),
        hRoot.mpr ⟨⟨h,hZero,hNN⟩,hC⟩,?_⟩
      intro p hp
      obtain ⟨_,_,hL,hR,_⟩ := off_short_true_root_fork_roster_literal N d L _ _ G base z hp
      exact Prod.ext (Fin.ext hL.symm) (Fin.ext hR.symm)
    · intro p hp
      have hNative := off_short_true_root_fork_roster_native N d L _ _ G base hp
      obtain ⟨_,_,hl,hr,_⟩ := longInjective_native_sector_unpack _ _ _ _ _ _ _ hNative
      have hCell : z∈offShortTrueRootForkRoster N d L l r G base := by
        unfold l r
        rw [hl,hr]
        exact hp
      obtain ⟨⟨_,hZero,hNN⟩,hC⟩ := hRoot.mp hCell
      have hPos := off_thin_native_cell_positive_count _ _ _ _ _ _ _ hNative
      have ha := p.1.isLt
      have hb := p.2.isLt
      exact hRead.mpr ⟨hNN,hZero,hC,by omega⟩
  · refine Finset.sum_congr rfl ?_
    intro p _
    apply congrArg (fun tag : DegreeGateHostMarkedObject→Bool=>
      offThinNativeSignedSector N d G base tag true)
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,P]

private theorem off_thin_empty_short_retained_bill (r L : ℕ) (base : Offer) :
    ∃ (D : ℕ→ℕ→ℕ) (B : ℕ→ℕ→ℝ),
      (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,∀ d≥D N i,
        ordinaryJointThinChargeMean r N i (fun G=>|offThinFullZeroRetainedHost N d L G base .emptyShort|)
          ≤B N i) ∧
      Tendsto (fun N=>(∑ i∈ordinaryThinBand N,B N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let I := Fin (L+1)×Fin (L+1)
  let C (N d : ℕ) (G : Graph) (p : I) := offThinNativeSignedSector N d G base
    (fun z=>decide (z∈offShortTrueRootForkRoster N d L p.1.val p.2.val G base)) true
  let B (p : I) (N i : ℕ) := offThinEmptyShortPrice L p.1.val p.2.val N i
  let H (N i : ℕ) (p : I) (D : ℕ) := ∀ d≥D,ordinaryJointThinChargeMean r N i (fun G=>|C N d G p|)≤B p N i
  have hEach : ∀ᶠ N : ℕ in atTop,∀ p : I,∀ i<lowerCommonSteps N,∃ D,H N i p D :=
    Filter.eventually_all.mpr (fun p=>off_thin_empty_short_bill r L p.1.val p.2.val base)
  let C₀ (N i : ℕ) (p : I) := if h : ∃ D,H N i p D then Classical.choose h else 0
  let D (N i : ℕ) := (univ : Finset I).sup (C₀ N i)
  have hPay : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ d≥D N i,∀ p : I,
      ordinaryJointThinChargeMean r N i (fun G=>|C N d G p|)≤B p N i := by
    filter_upwards [hEach] with N hEach
    intro i hi d hd p
    have hEx := hEach p i hi
    have hDepth : C₀ N i p≤d := (Finset.le_sup (f:=C₀ N i) (mem_univ p)).trans hd
    exact hEx.choose_spec d (by simpa only [C₀,dite_eq_left hEx] using hDepth)
  let K := (36*Real.exp 2+10)/Real.log 2
  have hK : 0<K := by unfold K; exact div_pos (by positivity) (Real.log_pos (by norm_num))
  have hRoom : ∀ᶠ N : ℕ in atTop,2*L≤longInjectiveMiddleLogCut N 10 := by
    have hLog := Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
    filter_upwards [hLog.eventually_ge_atTop ((2*(L:ℝ))/K)] with N hN
    have h := (div_le_iff₀ hK).mp hN
    rw [mul_comm _ K] at h
    change 2*L≤⌈K*Real.log (N:ℝ)⌉₊
    exact_mod_cast h.trans (Nat.le_ceil (K*Real.log (N:ℝ)))
  let B₀ (N i : ℕ) := ∑ p : I,B p N i
  refine ⟨D,B₀,?_,?_⟩
  · filter_upwards [hPay,hRoom] with N hPay hRoom
    intro i hi d hd
    let P := offLongRootJointGuard r N
    let G₀ := physicalCompleteGraph N
    let T := physicalCompleteOffers N
    have hLocal (G : Graph) (hG : P (0+i) G) :
        |offThinFullZeroRetainedHost N d L G base .emptyShort|≤∑ p : I,|C N d G p| := by
      rw [off_thin_empty_short_host_exact N d L G base hG.1.2.2 hRoom]
      exact abs_sum_le_sum_abs _ _
    refine (degree_gate_guarded_mean_mono_terminal T P _ _ i 0 G₀ hLocal).trans ?_
    rw [offShortGuardedFiniteSum (univ : Finset I) N i P (fun p G=>|C N d G p|)]
    exact sum_le_sum (fun p _=>hPay i (mem_Ico.mp hi).2 d hd p)
  · have hAll : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),B₀ N i)/(N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
      have H := tendsto_finsetSum (s:=(univ : Finset I))
        (fun p _=>off_thin_empty_short_bill_vanishes L p.1.val p.2.val)
      simp only [sum_const_zero] at H
      refine H.congr ?_
      intro N
      change (∑ p : I,(∑ i∈range (lowerCommonSteps N),B p N i)/(N:ℝ)^(3/2:ℝ)) =
        (∑ i∈range (lowerCommonSteps N),∑ p : I,B p N i)/(N:ℝ)^(3/2:ℝ)
      rw [←Finset.sum_div,Finset.sum_comm]
    have hNon : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤B₀ N i := by
      filter_upwards [hPay] with N hPay
      intro i hi
      apply sum_nonneg
      intro p _
      have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
        (fun _=>0) (fun G=>|C N (D N i) G p|) i 0 (physicalCompleteGraph N) (fun _ _=>abs_nonneg _)
      rw [ordinary_guarded_zero_score] at H
      exact H.trans (hPay i hi _ le_rfl p)
    exact off_thin_retained_window_sum_of_full_grid B₀
      (hNon.mono fun _ h i hi=>h i (mem_range.mp hi)) hAll

theorem off_thin_actual_injective_sector_path_of_cells
    (short : Bool) (r L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ)
    (hPos : OffThinJointTail r (offThinHostScorePath (fun n i G=>
      offThinFullZeroRetainedHost n (depth n i) L G base (offThinFullZeroCell short true))))
    (hEmpty : OffThinJointTail r (offThinHostScorePath (fun n i G=>
      offThinFullZeroRetainedHost n (depth n i) L G base (offThinFullZeroCell short false)))) :
    OffThinRetainedSectorPathSmall r L base depth (if short then .injectiveShort else .injectiveLong) := by
  apply off_thin_joint_tail_add_approx r _ _
    (offThinHostScorePath (fun n i G=>
      offThinRetainedSectorHost n (depth n i) L G base (if short then .injectiveShort else .injectiveLong)))
    hPos hEmpty
  intro ε hε
  apply Eventually.of_forall
  intro N w hw
  have hEq : offThinHostScorePath (fun n i G=>
        offThinRetainedSectorHost n (depth n i) L G base (if short then .injectiveShort else .injectiveLong)) N w=
      offThinHostScorePath (fun n i G=>offThinFullZeroRetainedHost n (depth n i) L G base
        (offThinFullZeroCell short true)) N w+
      offThinHostScorePath (fun n i G=>offThinFullZeroRetainedHost n (depth n i) L G base
        (offThinFullZeroCell short false)) N w := by
    unfold offThinHostScorePath
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    have hG : offLongRootJointGuard r N i G := by
      simpa only [G,Nat.zero_add,off_thin_native_middle_prefix_host_eq] using
        longInjective_accepted_stage_good (offLongRootJointGuard r N) 0
          (physicalCompleteGraph N) w hw i (mem_Ico.mp hi).2.le
    exact off_thin_actual_injective_host_split short N (depth N i) L G base hG.1.2.2
  rw [hEq,sub_self,abs_zero]
  positivity

theorem off_thin_actual_injective_short_path (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinRetainedSectorPathSmall r L base depth .injectiveShort := by
  obtain ⟨A,hA⟩ := off_thin_actual_positive_short_retained_path r L base
  obtain ⟨E,B,hE,hSum⟩ := off_thin_empty_short_retained_bill r L base
  refine ⟨fun N i=>max (A N i) (E N i),?_⟩
  intro depth hd
  apply off_thin_actual_injective_sector_path_of_cells true r L base depth
  · exact hA depth (fun N i=>(le_max_left _ _).trans (hd N i))
  · intro ε hε
    refine off_thin_joint_path_tail_of_host_means r
      (fun n i G=>offThinFullZeroRetainedHost n (depth n i) L G base .emptyShort) B ?_ hSum ε hε
    filter_upwards [hE] with N hE
    exact fun i hi=>hE i hi (depth N i) ((le_max_right _ _).trans (hd N i))

theorem off_thin_actual_injective_long_path (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinRetainedSectorPathSmall r L base depth .injectiveLong := by
  obtain ⟨Lpos,hPos⟩ := off_thin_actual_positive_long_path_abs r base
  obtain ⟨L₀,hEmpty⟩ := off_thin_actual_empty_long_host_abs_annealed_window r base
  refine ⟨max Lpos L₀,?_⟩
  intro L hL
  obtain ⟨Dpos,hDpos⟩ := hPos L ((le_max_left _ _).trans hL)
  obtain ⟨D₀,B,hD₀,hSum⟩ := hEmpty L ((le_max_right _ _).trans hL)
  refine ⟨fun N i=>max (Dpos N i) (D₀ N i),?_⟩
  intro depth hd
  apply off_thin_actual_injective_sector_path_of_cells false r L base depth
  · apply off_thin_joint_tail_of_eventual_bound
    intro ε hε
    filter_upwards [hDpos ε hε] with N hPay
    exact hPay (depth N) (fun i=>(le_max_left _ _).trans (hd N i))
  · intro ε hε
    refine off_thin_joint_path_tail_of_host_means r
      (fun n i G=>offThinFullZeroRetainedHost n (depth n i) L G base .emptyLong) B ?_ hSum ε hε
    filter_upwards [hD₀] with N hPay
    exact fun i hi=>hPay i hi (depth N i) ((le_max_right _ _).trans (hd N i))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
