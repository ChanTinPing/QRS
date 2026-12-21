module

public import TrueFourCycleThinActualSectorAtlas
public import TrueFourCycleThinPositiveOldOwner
public import TrueFourCycleThinEmptyOldOwner
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thin_actual_old_host_split
    (N d L : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N)) :
    offThinRetainedSectorHost N d L G base .returnOld=
      offThinOriginalPositiveOldScore N d (longInjectiveMiddleLogCut N 10) L G base+
      offThinOriginalEmptyOldScore N d (longInjectiveMiddleLogCut N 10) L G base := by
  let J := longInjectiveMiddleLogCut N 10
  let P (p : Bool) (z : DegreeGateHostMarkedObject) :=
    if p then offThinOriginalPositiveOld N d J L G base z else offThinOriginalEmptyOld N d J L G base z
  have hSum := off_thin_original_bank_score_partition (I:=Bool) N d G base
    (offThinRetainedSectorSelect N d L G base .returnOld) P
  have hAtlas (z : DegreeGateHostMarkedObject) (hz : z∈offThinOriginalBank N d G) (p : Bool) :
      P p z ↔ offThinRetainedSectorSelect N d L G base .returnOld z ∧
        decide (0<longInjectiveCommonCount z)=p := by
    have H := off_thin_original_bank_native N d G hG z hz
    unfold offThinRetainedSectorSelect
    rw [off_thin_native_cell_positive_count _ _ _ _ _ _ _ H]
    cases p
    · constructor
      · rintro ⟨ht,h0,hs⟩
        exact ⟨⟨by simpa only [h0,Nat.sub_zero] using hs,ht⟩,by simp [h0]⟩
      · rintro ⟨⟨hs,ht⟩,h0⟩
        have hk : longInjectiveCommonCount z=0 := Nat.eq_zero_of_not_pos (of_decide_eq_false h0)
        exact ⟨ht,hk,by simpa only [hk,Nat.sub_zero] using hs⟩
    · constructor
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
  exact h

theorem off_thin_actual_old_sector_path (r : ℕ) (base : Offer) :
    ∃ L₀ : ℕ,∀ L≥L₀,∃ D : ℕ→ℕ→ℕ,
      ∀ depth : ℕ→ℕ→ℕ,(∀ N i,D N i≤depth N i)→
        OffThinRetainedSectorPathSmall r L base depth .returnOld := by
  obtain ⟨Lpos,hA⟩ := off_thin_original_positive_old_abs_annealed r base
  obtain ⟨L₀,hE⟩ := off_thin_original_empty_old_abs_annealed r base
  refine ⟨max Lpos L₀,?_⟩
  intro L hL
  obtain ⟨A,X,hA,hX⟩ := hA L ((le_max_left _ _).trans hL)
  obtain ⟨E,Y,hE,hY⟩ := hE L ((le_max_right _ _).trans hL)
  let D (n i : ℕ) := max (A n i) (E n i)
  let B (n i : ℕ) := X n i+Y n i
  have hSum : Tendsto (fun n=>(∑ i∈ordinaryThinBand n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    simpa only [B,sum_add_distrib,add_div,add_zero] using hX.add hY
  refine ⟨D,?_⟩
  intro d hd ε hε
  refine off_thin_joint_path_tail_of_host_means r (fun n i G=>
    offThinRetainedSectorHost n (d n i) L G base .returnOld) B ?_ hSum ε hε
  filter_upwards [hA,hE] with N hA hE
  intro i hi
  let J := longInjectiveMiddleLogCut N 10
  let f (G : Graph) := |offThinOriginalPositiveOldScore N (d N i) J L G base|
  let g (G : Graph) := |offThinOriginalEmptyOldScore N (d N i) J L G base|
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offLongRootJointGuard r N)
    _ (fun G=>f G+g G) i 0 (physicalCompleteGraph N) ?_).trans ?_
  · intro G hg
    rw [off_thin_actual_old_host_split N (d N i) L G base hg.1.2.2]
    exact abs_add_le _ _
  · rw [degree_gate_guarded_mean_add]
    exact add_le_add (hA i hi (d N i) ((le_max_left _ _).trans (hd N i)))
      (hE i hi (d N i) ((le_max_right _ _).trans (hd N i)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
