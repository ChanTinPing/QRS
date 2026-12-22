module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinSelectedTailWindow
public import TrueFourCycleThinPositiveFreshShortOwner
public import TrueFourCycleThinEmptyOldOwner
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

private theorem off_thin_return_short_has_rectangle
    (N d L : ℕ) (G : Graph) (base : Offer) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G)
    (hTag : offThinOriginalMarkTag N d L G base z=.returnShort) :
    longInjectiveRawRect L z := by
  have hRoot : z.1.1≤z.1.2 := by
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp h
    obtain ⟨⟨m,n⟩,_,rfl⟩ := mem_image.mp hz
    exact (physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)).1.le
  let J := offNativeSelectedMarkLift N d z.2.1.1.length z.2.1.2.length
    (longInjectiveCommonCount z) G base z h
  unfold offThinOriginalMarkTag at hTag
  dsimp only at hTag
  rw [dite_eq_left h] at hTag
  change J.sector J.third (longInjectiveCommonCount z) (offThinRectangleCutoff L z)=.returnShort at hTag
  rw [off_thin_native_mark_sector_readout J hRoot L,off_first_return_short_iff] at hTag
  by_contra hn
  have hK := hTag.2.2.2.2.2
  simp only [longInjectiveRawRect] at hn
  rw [ite_eq_right hn] at hK
  exact Nat.not_lt_zero _ hK

theorem off_thin_actual_fresh_short_host_split (N d L : ℕ) (G : Graph) (base : Offer)
    (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base .returnShort=
      offThinOriginalPositiveShortFreshScore N d (longInjectiveMiddleLogCut N 10) L G base+
      offThinEmptyShortScore N d (longInjectiveMiddleLogCut N 10) L G base false := by
  let J := longInjectiveMiddleLogCut N 10
  let P (p : Bool) (z : DegreeGateHostMarkedObject) :=
    if p then offThinOriginalPositiveShortFresh N d J L G base z
    else offThinOriginalShortEmptyFresh N d J L G base z
  rw [off_thin_empty_short_fresh_score_original N d J L G base hG]
  have hAtlas (z : DegreeGateHostMarkedObject) (hz : z∈offThinOriginalBank N d G) (p : Bool) :
      P p z ↔ offThinRetainedSectorSelect N d L G base .returnShort z ∧
        decide (0<longInjectiveCommonCount z)=p := by
    have H := off_thin_original_bank_native N d G hG z hz
    have hRect : offThinOriginalMarkTag N d L G base z=.returnShort→longInjectiveRawRect L z :=
      off_thin_return_short_has_rectangle N d L G base z H
    unfold offThinRetainedSectorSelect
    rw [off_thin_native_cell_positive_count _ _ _ _ _ _ _ H]
    cases p
    · constructor
      · rintro ⟨ht,h0,hs,_⟩
        exact ⟨⟨by simpa only [h0,Nat.sub_zero] using hs,ht⟩,by simp [h0]⟩
      · rintro ⟨⟨hs,ht⟩,h0⟩
        have hk : longInjectiveCommonCount z=0 := Nat.eq_zero_of_not_pos (of_decide_eq_false h0)
        exact ⟨ht,hk,by simpa only [hk,Nat.sub_zero] using hs,hRect ht⟩
    · constructor
      · rintro ⟨ht,hk,hs,_⟩
        exact ⟨⟨hs,ht⟩,decide_eq_true hk⟩
      · rintro ⟨⟨hs,ht⟩,hk⟩
        exact ⟨ht,of_decide_eq_true hk,hs,hRect ht⟩
  have h := off_thin_original_bank_score_partition (I:=Bool) N d G base
    (offThinRetainedSectorSelect N d L G base .returnShort) P (fun z hz=>by
      constructor
      · intro hK
        refine ⟨decide (0<longInjectiveCommonCount z),(hAtlas z hz _).mpr ⟨hK,rfl⟩,?_⟩
        exact fun p hp=>((hAtlas z hz p).mp hp).2.symm
      · exact fun p hp=>((hAtlas z hz p).mp hp).1)
  rw [Fintype.sum_bool] at h
  exact h

private theorem off_thin_positive_short_fresh_host_cut_split
    (N d L : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (hCut : longInjectiveMiddleLogCut N 10≤offShortReleaseCutoff L N) :
    offThinOriginalPositiveShortFreshScore N d (offShortReleaseCutoff L N) L G base=
      offThinOriginalPositiveShortFreshScore N d (longInjectiveMiddleLogCut N 10) L G base+
        offThinNativeSignedSector N d G base (fun z=>decide (offThinNativeSelectedAbove N d
          (longInjectiveMiddleLogCut N 10) G (offThinOriginalPositiveShortFresh N d (offShortReleaseCutoff L N) L G base) z)) true := by
  let J := longInjectiveMiddleLogCut N 10
  let A := offThinOriginalPositiveShortFresh N d (offShortReleaseCutoff L N) L G base
  let R := offThinOriginalPositiveShortFresh N d J L G base
  let S := offThinNativeSelectedAbove N d J G A
  let P (p : Bool) := if p then R else S
  have hAtlas (z : DegreeGateHostMarkedObject) (hz : z∈offThinOriginalBank N d G) :
      (A z → ∃! p,P p z) ∧ (∀ p,P p z→A z) := by
    have h := off_thin_original_bank_native N d G hG z hz
    have hSize := off_thin_native_cell_positive_count _ _ _ _ _ _ _ h
    have hR : R z ↔ A z ∧ degreeGateNativePositiveCount N d G z≤J := by
      unfold R A offThinOriginalPositiveShortFresh
      rw [hSize]
      have H (hx : z.2.1.1.length+(z.2.1.2.length-longInjectiveCommonCount z)≤J) :=
        hx.trans hCut
      constructor
      · rintro ⟨ht,hk,hs,hr⟩
        exact ⟨⟨ht,hk,H hs,hr⟩,hs⟩
      · rintro ⟨⟨ht,hk,_,hr⟩,hs⟩
        exact ⟨ht,hk,hs,hr⟩
    constructor
    · intro hA
      by_cases hJ : degreeGateNativePositiveCount N d G z≤J
      · refine ⟨true,hR.mpr ⟨hA,hJ⟩,?_⟩
        intro p hp
        cases p
        · exact False.elim ((not_lt_of_ge hJ) (show S z from hp).2)
        · rfl
      · refine ⟨false,⟨hA,lt_of_not_ge hJ⟩,?_⟩
        intro p hp
        cases p
        · rfl
        · exact False.elim (hJ (hR.mp hp).2)
    · intro p hp
      cases p
      · exact (show S z from hp).1
      · exact (hR.mp hp).1
  have H := off_thin_original_bank_score_partition (I:=Bool) N d G base A P hAtlas
  rw [Fintype.sum_bool] at H
  exact H

theorem off_thin_actual_positive_fresh_short_path (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinJointTail r (offThinHostScorePath (fun n i G=>
        offThinOriginalPositiveShortFreshScore n (depth n i) (longInjectiveMiddleLogCut n 10) L G base)) := by
  obtain ⟨A,hA,hSum⟩ := off_thin_original_positive_short_fresh_archive_abs_annealed r L base
  obtain ⟨_,D,hD,_,hPay⟩ := off_thin_actual_selected_tail_path_abs r L base A
  refine ⟨D,?_⟩
  intro depth hd
  let F (n i : ℕ) (G : Graph) :=
    offThinOriginalPositiveShortFreshScore n (depth n i) (offShortReleaseCutoff L n) L G base
  let R (n i : ℕ) (G : Graph) :=
    offThinOriginalPositiveShortFreshScore n (depth n i) (longInjectiveMiddleLogCut n 10) L G base
  have hF : OffThinJointTail r (offThinHostScorePath F) := by
    intro ε hε
    refine off_thin_joint_path_tail_of_host_means r F (offThinFreshArchiveShortBill L) ?_ hSum ε hε
    filter_upwards [hA] with N hA
    exact fun i hi=>hA i hi (depth N i) ((hD N i).trans (hd N i))
  apply off_thin_joint_tail_add_approx r (offThinHostScorePath F) (fun _ _=>0)
    (offThinHostScorePath R) hF (off_thin_joint_tail_zero r)
  intro ε hε
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hErr := ((tendsto_rpow_neg_atTop (show (0:ℝ)<4 by norm_num)).comp hCast).const_mul (97:ℝ)
  simp only [mul_zero] at hErr
  filter_upwards [hPay,off_thin_native_log_cut_le_old L,hErr.eventually (eventually_le_nhds hε),
    eventually_ge_atTop (1:ℕ)] with N hPay hCut hErr hN
  intro w hw
  let P (i : ℕ) (G : Graph) := offThinOriginalPositiveShortFresh N (depth N i) (offShortReleaseCutoff L N) L G base
  let X := offThinNativeSelectedTailPath N (depth N) base P w
  have hEq : offThinHostScorePath F N w=offThinHostScorePath R N w+X := by
    unfold offThinHostScorePath X offThinNativeSelectedTailPath
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    have hG : offLongRootJointGuard r N i G := by
      simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
        longInjective_accepted_stage_good (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w hw i (mem_Ico.mp hi).2.le
    exact off_thin_positive_short_fresh_host_cut_split N (depth N i) L G base hG.1.2.2 hCut
  have hX : |X|≤97*(N:ℝ)^(-4:ℝ) := hPay (depth N) (hd N) P w hw
  have hRpow : 1≤(N:ℝ)^(3/2:ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  rw [add_zero,hEq,show offThinHostScorePath R N w-(offThinHostScorePath R N w+X)= -X by ring,abs_neg]
  exact (hX.trans hErr).trans (le_mul_of_one_le_right hε.le hRpow)

theorem off_thin_actual_fresh_short_sector_path (r L : ℕ) (base : Offer) :
    ∃ D : ℕ→ℕ→ℕ,∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
      OffThinRetainedSectorPathSmall r L base depth .returnShort := by
  obtain ⟨A,hA⟩ := off_thin_actual_positive_fresh_short_path r L base
  obtain ⟨B,hB,hSum⟩ := off_thin_empty_short_actual_abs_annealed r L base false
  refine ⟨fun N i=>max (A N i) (B N i),?_⟩
  intro depth hd
  let F (n i : ℕ) (G : Graph) :=
    offThinOriginalPositiveShortFreshScore n (depth n i) (longInjectiveMiddleLogCut n 10) L G base
  let R (n i : ℕ) (G : Graph) :=
    offThinEmptyShortScore n (depth n i) (longInjectiveMiddleLogCut n 10) L G base false
  let S (n i : ℕ) (G : Graph) := offThinRetainedSectorHost n (depth n i) L G base .returnShort
  have hF : OffThinJointTail r (offThinHostScorePath F) :=
    hA depth (fun N i=>(le_max_left _ _).trans (hd N i))
  have hR : OffThinJointTail r (offThinHostScorePath R) := by
    intro ε hε
    refine off_thin_joint_path_tail_of_host_means r R (offThinEmptyShortBill L) ?_ hSum ε hε
    filter_upwards [hB] with N hB
    exact fun i hi=>hB i hi (depth N i) ((le_max_right _ _).trans (hd N i))
  apply off_thin_joint_tail_add_approx r (offThinHostScorePath F) (offThinHostScorePath R)
    (offThinHostScorePath S) hF hR
  intro ε hε
  apply Eventually.of_forall
  intro N w hw
  have hEq : offThinHostScorePath S N w=offThinHostScorePath F N w+offThinHostScorePath R N w := by
    unfold offThinHostScorePath
    rw [←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w
    have hG : offLongRootJointGuard r N i G := by
      simpa only [G,off_thin_native_middle_prefix_host_eq,Nat.zero_add] using
        longInjective_accepted_stage_good (offLongRootJointGuard r N) 0 (physicalCompleteGraph N) w hw i (mem_Ico.mp hi).2.le
    exact off_thin_actual_fresh_short_host_split N (depth N i) L G base hG.1.2.2
  rw [hEq,sub_self,abs_zero]
  positivity

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
