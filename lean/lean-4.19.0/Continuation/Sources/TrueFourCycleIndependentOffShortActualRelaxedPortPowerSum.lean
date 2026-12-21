module

public import TrueFourCycleIndependentOffShortActualAllPortsRelaxation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Count the signed relaxed list of one exact physical port by
the physical root-to-pivot power, with signs and ForkMass intact. -/
theorem off_short_actual_relaxed_port_power_sum
    (N d a b J : ℕ) (G : Graph) (e : CutEdge G)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (h : ℝ) (hh : 0<h) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let f := offShortActualLocalPivot N d a b G p
    let A := offShortActualPortWordsAtRoot N d a b J G e p
    (∑ W∈A,offShortActualPortLeadingWeight (G:=G) (T:=T) h a b W) =
      ∑ k∈range (J+1), (h^k*(((physicalTransition G T hw h)^k) (Pi.single f 1) e))*
        ((-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1) := by
  intro T hw f A
  let s := offShortActualLocalStart N d a b G p
  change (∑ W∈(range (J+1)).biUnion (fun k=>offShortTrueBackToRoot hw e k s),
    offShortActualPortLeadingWeight h a b W)=_
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    have hC : h⁻¹^k*((offShortTrueBackToRoot hw e k s).card:ℝ) =
        ((physicalTransition G T hw h)^k) (Pi.single f 1) e :=
      off_short_true_back_to_root_card_at_original_root hw h e s k
    have hCount : ((offShortTrueBackToRoot hw e k s).card:ℝ) =
        h^k*(((physicalTransition G T hw h)^k) (Pi.single f 1) e) := by
      rw [←hC,←mul_assoc,←mul_pow,mul_inv_cancel₀ hh.ne',one_pow,one_mul]
    rw [←hCount]
    symm
    calc
      _ = ∑ _W∈offShortTrueBackToRoot hw e k s,
          (-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1 := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro W hW
        simp only [offShortActualPortLeadingWeight,(off_short_true_back_to_root_legal hw e k s W hW).1]
  · intro k _ l _ hNe
    apply Finset.disjoint_left.mpr
    intro W hk hl
    exact hNe ((off_short_true_back_to_root_legal hw e k s W hk).1.symm.trans
      (off_short_true_back_to_root_legal hw e l s W hl).1)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy