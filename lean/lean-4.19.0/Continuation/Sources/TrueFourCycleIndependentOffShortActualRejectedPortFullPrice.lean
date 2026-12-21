module

public import TrueFourCycleIndependentOffShortActualBoundaryColumn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Glue the three literal sublists at one physical host, before
the guarded mean. The residual rejected-word count is precisely
the one already paid by ca707840. -/
theorem off_short_actual_rejected_port_full_price
    (N d B L J a b : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (ha : a≤L) (hb : b≤L) (h ζ : ℝ) (hh : 1≤h) (hζ : 0≤ζ)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let S := degreeGateNormHorizon h
    let x := S*(2*(1+ζ))
    let s := offShortActualLocalStart N d a b G p
    let A (e : CutEdge G) := offShortActualPortWordsAtRoot N d a b J G e p
    let m (W : List (OffFreshBackwardMove G T)) :=
      degreeGateModelQ h 1*degreeGateForkMass h a b (W.length+1) 1
    (∑ e : CutEdge G, (((∑ W∈(A e).filter (fun W=>W.length<B),m W) +
      (∑ W∈(A e).filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),m W))+
      (∑ W∈(A e).filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ j,¬offFreshActualBadLabelAt s W j),m W))) ≤
      (degreeGateModelQ h 1*((a+b).choose a:ℝ)*S^(1+a+b)*h⁻¹^(1+a+b))*
        ((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2) +
      degreeGateModelQ h 1*(∑ k∈range (J+1),((offShortActualLocalRejectedWords
        N d a b G p k).card:ℝ)*degreeGateForkMass h a b (k+1) 1) := by
  intro T S x s A m
  rw [Finset.sum_add_distrib]
  refine add_le_add (off_short_actual_port_boundary_column N d B L J a b G p ha hb
    h ζ hh hζ hSmall hClock hq hRow) ?_
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let Q (W : List (OffFreshBackwardMove G T)) := B≤W.length ∧ W.length+1+a+b≤J ∧
    ¬∀ j,¬offFreshActualBadLabelAt s W j
  let F (e : CutEdge G) (k : ℕ) := (offShortTrueBackToRoot hw e k s).filter Q
  have hSplit (e : CutEdge G) : (A e).filter Q=(range (J+1)).biUnion (F e) := by
    ext W
    simp only [A,offShortActualPortWordsAtRoot,F,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨k,hk,hW⟩,hQ⟩
      exact ⟨k,hk,hW,hQ⟩
    · rintro ⟨k,hk,hW,hQ⟩
      exact ⟨⟨k,hk,hW⟩,hQ⟩
  have hSummand (e : CutEdge G) :
      (∑ W∈(A e).filter Q,m W) =
      ∑ k∈range (J+1),((F e k).card:ℝ)*
        (degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1) := by
    rw [hSplit,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ _W∈F e k,degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1 := by
          apply Finset.sum_congr rfl
          intro W hW
          have hLen := (off_short_true_back_to_root_legal hw e k s W (Finset.mem_filter.mp hW).1).1
          simp only [m,hLen]
        _ = _ := by simp
    · intro k _ l _ hne
      apply Finset.disjoint_left.mpr
      intro W hK hL
      exact hne ((off_short_true_back_to_root_legal hw e k s W (Finset.mem_filter.mp hK).1).1.symm.trans
        (off_short_true_back_to_root_legal hw e l s W (Finset.mem_filter.mp hL).1).1)
  change (∑ e : CutEdge G,∑ W∈(A e).filter Q,m W)≤_
  simp_rw [hSummand]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [←Finset.sum_mul,←Nat.cast_sum]
  have hPaid := off_short_actual_rejected_real_word_column N d a b B J k G p
  have hPos : 0≤degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1 :=
    mul_nonneg hq (degree_gate_fork_mass_pos h (by linarith) a b (k+1))
  rw [mul_left_comm (degreeGateModelQ h 1)]
  apply mul_le_mul_of_nonneg_right _ hPos
  exact_mod_cast hPaid

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
