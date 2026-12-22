module

public import BookPrivateCavitySameMStaticTrueDegreeGateSubTape
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

theorem degree_gate_measurable_direct_tape_extend (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (q : DegreeGateWordOffer) :
    Measurable (fun x=>degreeGateDirectTapeExtend T d e p x q) := by
  by_cases h : q∈degreeGateDirectRoster T d e p
  · simpa [degreeGateDirectTapeExtend,h] using
      (measurable_pi_apply (⟨q,h⟩ : {i // i∈degreeGateDirectRoster T d e p}))
  · simp only [degreeGateDirectTapeExtend,dite_eq_right h]
    exact measurable_const

theorem degree_gate_actual_global_candidate_mass (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (μ : Offer→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)]
    (W : DegreeGateWord) (t : Offer) (hW : (W,t)∈degreeGateDirectRoster T d e p)
    (s : ℝ) :
    let K := degreeGateEdgeCatalog T
    let q := degreeGateWordEnd e W
    let j := d-W.length-1
    (Measure.pi fun z : ↥(degreeGateDirectRoster T d e p)=>μ z.1.2)
      {x | degreeGateFiniteConeFailure T d e (degreeGateDirectTapeExtend T d e p x) s (W,t)} =
      1 - K.gatedBranchLaw μ j q t (K.gatedHit j q t s) := by
  intro K q j
  let r := degreeGateWordLast p W
  have hSpec := (degree_gate_direct_roster_spec T d e p W t).mp hW
  have hLen := hSpec.2.1
  have hd : d-W.length = j+1 := by dsimp [j]; omega
  let g (z : ↥(degreeGateDirectRoster T (j+1) q r)) :
      ↥(degreeGateDirectRoster T d e p) :=
    ⟨degreeGatePrependCandidate W z.1,
      (degree_gate_prefix_roster_exact T d e p W hSpec.1 _).mpr (hd.symm ▸ z.2)⟩
  have hg : Function.Injective g := by
    intro x y h
    have he := congrArg Subtype.val h
    change (W++x.1.1,x.1.2)=(W++y.1.1,y.1.2) at he
    exact Subtype.ext (Prod.ext (List.append_cancel_left (Prod.mk.inj he).1)
      (Prod.mk.inj he).2)
  have hmp := degree_gate_subtape_preserving g hg (fun z=>μ z.1.2)
  let a : K.privateOffers q r := ⟨t,(degree_gate_edge_catalog_first T q r).symm ▸
    (mem_filter.mpr ⟨hSpec.2.2.1,hSpec.2.2.2⟩)⟩
  let E := {x | degreeGateCandidateFailure T j q
    (degreeGateDirectTapeExtend T (j+1) q r x) s t}
  have hE : MeasurableSet E := degree_gate_branch_measurable T j q _ _ t measurable_const
    (degree_gate_measurable_direct_tape_extend T (j+1) q r)
  change _ = 1-K.gatedBranchLaw μ j q a.1 (K.gatedHit j q a.1 s)
  rw [←degree_gate_actual_one_candidate_mass T j q r μ a s]
  change _ = (Measure.pi fun z=>μ (g z).1.2) E
  rw [←hmp.measure_preimage hE.nullMeasurableSet]
  congr 1
  ext x
  let C := (degreeGateDirectTapeExtend T d e p x) ∘ degreeGatePrependCandidate W
  let D := degreeGateDirectTapeExtend T (j+1) q r (fun z=>x (g z))
  change degreeGateCandidateFailure T j q C s t ↔ degreeGateCandidateFailure T j q D s t
  have hCl : ∀ z∈degreeGateDirectRoster T (j+1) q r,C z=D z := by
    intro z hz
    have hg := (g ⟨z,hz⟩).2
    simp [C,D,degreeGateDirectTapeExtend,hz,g,hg]
  have ht : t ∈ degreeGateFirstOffers T q r := degree_gate_edge_catalog_first T q r ▸ a.2
  unfold degreeGateCandidateFailure
  rw [hCl _ ((degree_gate_direct_root_offer T j q r t).mpr ht)]
  apply not_congr
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro y hy
  apply degree_gate_direct_survives_congr
  intro z hz
  exact hCl _ ((degree_gate_direct_child_roster T j q r t y ht hy z).mpr hz)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
