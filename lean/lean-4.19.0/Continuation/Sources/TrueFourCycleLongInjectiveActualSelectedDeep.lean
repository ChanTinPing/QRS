module

public import TrueFourCycleLongInjectiveSelectedDeep
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDeepRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- Original physical one-orientation two-mark list, twice, selecting
maximum actual word length before integrating the dial. -/
def longInjectivePhysicalSelectedDeep (N d q : ℕ) (G : Graph) (e : Edge)
    (τ : Offer) (Select : DegreeGateHostMarkedObject→Prop) (a : ℝ) : ℝ :=
  2*((degreeGatePhysicalRootMarks N d G e τ).map fun z=>
    let w : DegreeGateHostMarkedObject := (e,(z.1.1.1,z.2.1.1.1),τ)
    if (decide (DegreeGateDeepMark d q w)) && decide (Select w) then
      degreeGateNativeMarkedCoefficient N d G 1 a w else 0).sum

theorem longInjective_actual_selected_deep_uniform (N q : ℕ) (G : Graph)
    (u v : ℕ) (hE : canonicalEdge u v∈G) (base τ : Offer) :
    ∃ E : ℕ→ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (a≤1)] (Select : DegreeGateHostMarkedObject→Prop),
        |longInjectivePhysicalSelectedDeep N d q G (canonicalEdge u v) τ Select a.toReal|≤E d := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨E,hE₀,hTail⟩ := longInjective_raw_selected_deep_uniform G T
    (fun _ h=>(mem_filter.mp h).2) u v hE base τ q
  refine ⟨E,hE₀,?_⟩
  intro d a ha Select
  let e := canonicalEdge u v
  let U := degreeGateDirectRoster T d e none
  let Keep (i j : ↥U) :=
    decide (Select (e,(i.val.1,j.val.1),τ))
  have H := hTail d a 1 (by norm_num) Keep
  unfold longInjectivePhysicalSelectedDeep
  have hEq :
      List.map (fun z=>
        if (decide (DegreeGateDeepMark d q (e,(z.1.1.1,z.2.1.1.1),τ))) &&
            decide (Select (e,(z.1.1.1,z.2.1.1.1),τ)) then
          degreeGateNativeMarkedCoefficient N d G 1 a.toReal (e,(z.1.1.1,z.2.1.1.1),τ)
        else 0) (degreeGatePhysicalRootMarks N d G e τ) =
      List.map (fun z=>
        if (decide (d-q≤max z.1.1.1.length z.2.1.1.1.length)) && Keep z.1 z.2.1 then
          degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
            (degreeGateDirectPay T d e none 1))) z.2.2 ∅ a.toReal
        else 0) (degreeGatePhysicalRootMarks N d G e τ) := by
    apply List.map_congr_left
    intro z hz
    have h := degree_gate_physical_mark_coeff_exact N d G e τ 1 a.toReal z hz
    simp only [Bool.and_eq_true_iff,Keep,decide_eq_true_eq]
    split
    · rename_i hdeep
      erw [ite_eq_left hdeep]
      exact h.symm
    · rename_i hdeep
      erw [ite_eq_right hdeep]
  change |2* (List.map _ (degreeGatePhysicalRootMarks N d G e τ)).sum|≤E d
  rw [hEq]
  exact H

theorem longInjective_actual_deep_choose_depth (N q : ℕ) (G : Graph)
    (e : Edge) (he : e∈G) (hSort : e.1≤e.2) (base τ : Offer) (ε : ℝ) (hε : 0<ε) :
    ∃ D : ℕ,∀ d≥D,∀ (a : ℝ≥0∞) [Fact (a≤1)] (Select : DegreeGateHostMarkedObject→Prop),
        |longInjectivePhysicalSelectedDeep N d q G e τ Select a.toReal|≤ε := by
  have hCanon : canonicalEdge e.1 e.2=e := Prod.ext (min_eq_left hSort) (max_eq_right hSort)
  obtain ⟨E,hE,hT⟩ := longInjective_actual_selected_deep_uniform N q G e.1 e.2
    (hCanon.symm ▸ he) base τ
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hE.eventually (eventually_le_nhds hε))
  refine ⟨D,fun d hd a ha Select=>?_⟩
  have H := hT d a Select
  rw [hCanon] at H
  exact H.trans (hD d hd)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
