module

public import TrueFourCycleLongInjectiveActualRetainedRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveActualOrientedRootSet
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  (liveProposals (physicalCompleteOffers N) G).biUnion fun τ=>
    (range (J+1)).biUnion fun k=>offShortActualOneOrientedCell N d k B L J G base τ e hS

theorem longInjective_actual_oriented_root_type
    (N d B L J k : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    {z : DegreeGateHostMarkedObject}
    (hz : z∈offShortActualOneOrientedCell N d k B L J G base τ e hS) :
    z.1=e.val ∧ z.2.2=τ ∧
      ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k+1 := by
  have H := off_short_literal_ordered_union_read N d k B L J G base τ e hS he z (mem_union_left _ hz)
  exact ⟨H.1,H.2.1,H.2.2.1.2.2⟩

theorem longInjective_actual_oriented_root_set_sum
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (dial : ℝ) :
    (∑ z∈longInjectiveActualOrientedRootSet N d B L J G base e hS,
      degreeGateNativeMarkedCoefficient N d G 1 dial z)=
      offShortActualOneOrientedRow N d B L J G base e hS dial := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  let I := range (J+1)
  let A (τ : Offer) (k : ℕ) := offShortActualOneOrientedCell N d k B L J G base τ e hS
  have hτ : (T : Set Offer).PairwiseDisjoint (fun τ=>I.biUnion (A τ)) := by
    intro τ _ σ _ hNe
    change Disjoint (I.biUnion (A τ)) (I.biUnion (A σ))
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hw
    apply hNe
    exact (longInjective_actual_oriented_root_type N d B L J k G base τ e hS he hk).2.1.symm.trans
      (longInjective_actual_oriented_root_type N d B L J l G base σ e hS he hl).2.1
  have hk (τ : Offer) : (I : Set ℕ).PairwiseDisjoint (A τ) := by
    intro k _ l _ hNe
    change Disjoint (A τ k) (A τ l)
    apply disjoint_left.mpr
    intro z hz hw
    have HV := (longInjective_actual_oriented_root_type N d B L J k G base τ e hS he hz).2.2
    have HW := (longInjective_actual_oriented_root_type N d B L J l G base τ e hS he hw).2.2
    have HH := (HV k).symm.trans (HW k)
    have HI := (HV l).symm.trans (HW l)
    exact hNe (by have h₁ := HH.mp (by omega); have h₂ := HI.mpr (by omega); omega)
  unfold longInjectiveActualOrientedRootSet offShortActualOneOrientedRow
  rw [show liveProposals (physicalCompleteOffers N) G=T from rfl,Finset.sum_biUnion hτ]
  exact sum_congr rfl (fun τ _=>Finset.sum_biUnion (hk τ))

theorem longInjective_actual_oriented_root_subset
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) (_hL : L≤J) :
    longInjectiveActualOrientedRootSet N d B L J G base e hS⊆
      longInjectiveActualOrientedRootSet N d B J J G base e hS := by
  intro z hz
  obtain ⟨τ,hτ,hz⟩ := mem_biUnion.mp hz
  obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
  obtain ⟨h0,hA,hWin,hRest⟩ := mem_filter.mp hz
  have hWin' : OffShortInjectiveNativeWindow B J J k z.2.1.1 z.2.1.2 := by
    unfold OffShortInjectiveNativeWindow at *
    exact ⟨hWin.1,by omega,by omega,hWin.2.2.2⟩
  exact mem_biUnion.mpr ⟨τ,hτ,mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨h0,hA,hWin',hRest⟩⟩⟩

def longInjectiveActualOrientedLongRootSet
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  longInjectiveActualOrientedRootSet N d B J J G base e hS\
    longInjectiveActualOrientedRootSet N d B L J G base e hS

theorem longInjective_actual_oriented_long_root_sum
    (N d B L J : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hL : L≤J) (dial : ℝ) :
    (∑ z∈longInjectiveActualOrientedLongRootSet N d B L J G base e hS,
      degreeGateNativeMarkedCoefficient N d G 1 dial z)=
    offShortActualOneOrientedRow N d B J J G base e hS dial-
      offShortActualOneOrientedRow N d B L J G base e hS dial := by
  have H := Finset.sum_sdiff (f:=degreeGateNativeMarkedCoefficient N d G 1 dial)
    (longInjective_actual_oriented_root_subset N d B L J G base e hS hL)
  rw [longInjective_actual_oriented_root_set_sum N d B L J G base e hS he dial,
    longInjective_actual_oriented_root_set_sum N d B J J G base e hS he dial] at H
  unfold longInjectiveActualOrientedLongRootSet
  linarith only [H]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
