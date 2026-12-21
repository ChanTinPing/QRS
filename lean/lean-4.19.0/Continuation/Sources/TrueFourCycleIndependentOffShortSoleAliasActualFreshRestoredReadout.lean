module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootKernel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact weighted readout of restored *native* coefficients at a root.
The backward path varies but its clock weight is fixed by its retained depth.
No absolute value and no extra transpose of the two local arms. -/
theorem off_short_actual_fresh_restored_root_readout (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ G,offShortReleaseGood N i G→
    ∀ (d B a b : ℕ) (base : Offer) (shared : Bool) (e : CutEdge G) (h : ℝ),
    let J := offShortReleaseCutoff L N
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    J<d →
    offShortFreshActualRestoredRoot N d L B a b G base shared h e =
      ∑ f : CutEdge G,∑ p∈offShortFreshActualPortsAtPivot N d L a b G base shared f,
        let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
        ∑ k∈offShortFreshKeptDepths J B a b,
          (((offShortTrueBackToRoot hw e k s).filter
            (fun R=>∀ j,¬offFreshActualBadLabelAt s R j)).card:ℝ)*
              (h*((-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*
                degreeGateForkMass h a b (k+1) 1))) := by
  filter_upwards [off_short_fresh_actual_positive_key_card_eq L] with N hN
  intro i hi G hg d B a b base shared e h J T hw hd
  unfold offShortFreshActualRestoredRoot
  calc
    _ = ∑ k∈offShortFreshKeptDepths J B a b,∑ f : CutEdge G,
        ∑ p∈offShortFreshActualPortsAtPivot N d L a b G base shared f,
          let s : OffFreshBackwardState G := (f,offNativePairFootprint f.val p.2.1 p.2.2)
          (((offShortTrueBackToRoot hw e k s).filter
            (fun R=>∀ j,¬offFreshActualBadLabelAt s R j)).card:ℝ)*
              (h*((-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*
                degreeGateForkMass h a b (k+1) 1))) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨_,hkB,hkJ⟩ := Finset.mem_filter.mp hk
        rw [hN i hi G hg d B a b k base shared e hkB hkJ hd]
        unfold offShortFreshActualCompatibleWordFibre
        simp only [Finset.card_sigma,Nat.cast_sum,mul_assoc,Finset.sum_mul]
        rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
