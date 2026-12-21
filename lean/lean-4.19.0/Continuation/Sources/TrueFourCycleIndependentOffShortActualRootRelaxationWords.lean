module

public import TrueFourCycleIndependentOffShortActualCompatibleWordUnion
public import TrueFourCycleIndependentOffShortActualRelaxedAllPortsKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual second debt is exactly the removal of three explicit
sublists from the relaxed kernel: head, upper cutoff, and first-old. -/
theorem off_short_actual_root_relaxation_debt_rejected_words
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComplete : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hD : J<d) (h : ℝ) (hh : 0<h) (hq : 0≤degreeGateModelQ h 1) :
    |offShortActualRootRelaxationDebt N d B L J G base e hSort h|≤
    ∑ a∈range (L+1),∑ b∈range (L+1),
      ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
        (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
      let A := offShortActualPortWordsAtRoot N d a b J G e p
      let s := offShortActualLocalStart N d a b G p
      let m (W : List (OffFreshBackwardMove G (liveProposals (physicalCompleteOffers N) G))) :=
        degreeGateModelQ h 1*degreeGateForkMass h a b (W.length+1) 1
      (∑ W∈A.filter (fun W=>W.length<B),m W)+
      (∑ W∈A.filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),m W)+
      (∑ W∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ i,¬offFreshActualBadLabelAt s W i),m W) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    Finset.mem_filter.mpr ⟨hComplete e.property,List.mem_toFinset.mp e.property⟩
  let Y (a b : ℕ) :=
    (degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
      (fun p=>p.val∈offShortCleanLocalPorts N d a b G)
  let P (a b : ℕ) (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :=
    fun W : List (OffFreshBackwardMove G T)=>B≤W.length ∧ W.length+1+a+b≤J ∧
      ∀ i,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p) W i
  let F a b p := offShortActualPortWordsAtRoot N d a b J G e p
  let v a b := offShortActualPortLeadingWeight (G:=G) (T:=T) h a b
  have hLead : offShortActualCompatibleLeadingRow N d B L J G base e hSort h =
      ∑ a∈range (L+1),∑ b∈range (L+1),∑ p∈Y a b,∑ W∈(F a b p).filter (P a b p),v a b W := by
    unfold offShortActualCompatibleLeadingRow
    change 2*(∑ τ∈T,∑ k∈range (J+1),∑ z∈offShortActualOneOrientedCell N d k B L J G base τ e hSort,
      offShortActualNativeLeadingWeight h k z)=_
    rw [Finset.mul_sum]
    have hCell (τ k a b) (ha : a∈range (L+1)) (hb : b∈range (L+1)) :
        (∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort,
          offShortActualNativeLeadingWeight h k z)=
        ∑ p∈(Y a b).filter (fun p=>p.val.2.2=τ),
          ∑ W∈(offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)).filter (P a b p),
          v a b W := by
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      by_cases hWin : B≤k ∧ k+1+a+b≤J
      · simpa only [Y,Finset.filter_filter,P,v] using off_short_actual_compatible_cell_word_weight
          N d k B L J a b G base τ e hSort hComplete hWin.1 hWin.2 hD (by omega) (by omega) h
      · have hLeft : offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro z hz
          obtain ⟨hU,hA,hB⟩ := Finset.mem_filter.mp hz
          obtain ⟨_,_,_,hWin',_,_⟩ :=
            off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hU
          exact hWin ⟨hWin'.1,by have := hWin'.2.2.2; omega⟩
        rw [hLeft,Finset.sum_empty]
        symm
        apply Finset.sum_eq_zero
        intro p _
        apply Finset.sum_eq_zero
        intro W hW
        obtain ⟨hW,hP⟩ := Finset.mem_filter.mp hW
        have hLen := (off_short_true_back_to_root_legal hw e k _ W hW).1
        exact (hWin (by simpa only [P,hLen] using And.intro hP.1 hP.2.1)).elim
    let Z τ k a b := ∑ p∈(Y a b).filter (fun p=>p.val.2.2=τ),
          ∑ W∈(offShortTrueBackToRoot hw e k (offShortActualLocalStart N d a b G p)).filter (P a b p),
          v a b W
    calc
      _ = ∑ τ∈T,∑ k∈range (J+1),∑ a∈range (L+1),∑ b∈range (L+1), Z τ k a b := by
        apply Finset.sum_congr rfl
        intro τ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [off_short_actual_tau_depth_arm_leading_partition N d k B L J G base τ e hSort he h hh]
        exact Finset.sum_congr rfl (fun a ha=>Finset.sum_congr rfl (fun b hb=>hCell τ k a b ha hb))
      _ = ∑ a∈range (L+1),∑ b∈range (L+1),∑ τ∈T,∑ k∈range (J+1),Z τ k a b := by
        simp_rw [Finset.sum_comm (s:=range (J+1))]
        rw [Finset.sum_comm (s:=T)]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm (s:=T)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        exact off_short_actual_compatible_word_union N d B J a b G e h
  unfold offShortActualRootRelaxationDebt
  rw [hLead,←sub_neg_eq_add,off_short_actual_relaxed_all_ports_kernel N d L J G e h hh]
  simp only [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _=>?_ )
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _=>
    off_short_actual_all_ports_relaxation N d B J a b G e h hh hq)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
