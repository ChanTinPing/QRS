module

public import TrueFourCycleIndependentOffShortActualReleaseHarmonic
public import TrueFourCycleIndependentOffFreshDeepActualHostAllDials
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology ENNReal
noncomputable section

/-- The true prefix host is a sublist of the physical initial graph.
This finite carrier is enough to choose one residual depth, before
any original root, dial, or accepted-prefix fiber is selected. -/
theorem off_short_release_actual_all_dial_depth :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let ζ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let X := (N:ℝ)^offShortReleaseV
    let E := degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X
    let ρ := 8*S/h
    ∃ D : ℕ,∀ G : Graph,G.Sublist (physicalCompleteGraph N)→ offDeepWheelGood N i G →
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      let K := degreeGateEdgeCatalog T
      let C := physicalCatalog G T hw
      ∀ j≥D,∀ (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ t∈Icc (0:ℝ) 1,
        |(∏ q∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q t).toReal))-
            degreeGateModelQ h t|≤((1+6*ρ)*Real.exp E-1+ζ)*degreeGateModelQ h t) ∧
      (∀ (e : CutEdge G) (q : CutFace T),q∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q.1 t).toReal≤ρ+ζ) := by
  have hv : 0<offShortReleaseV := off_short_release_exponents.1
  have hv5 : 5*offShortReleaseV<offDeepGamma := by
    norm_num [offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  filter_upwards [off_fresh_deep_actual_host_calibration_all_dials hv,
    off_fresh_short_deep_gradient_parameters hv hv5] with N hCal hNum
  intro i hi h S ζ X E ρ
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  obtain ⟨hX,hS,hh,hInv,hζ1,_,hSmall⟩ := hNum i hi'
  have hζ : 0<ζ := (div_pos (by norm_num) (by linarith : 0<h)).trans_le hInv
  let A : Finset Graph := ((physicalCompleteGraph N).sublists.toFinset).filter
    (fun G=>offDeepWheelGood N i G)
  have hG (G : A) : offDeepWheelGood N i G.val :=
    (Finset.mem_filter.mp G.property).2
  let f (G : A) := Classical.choose (hCal i G.val (hG G) X ζ ζ hX hS le_rfl
    hζ1 le_rfl hInv hζ hSmall)
  let D := Finset.univ.sup f
  refine ⟨D,?_⟩
  intro G hSub hGood T hw K C j hj τ a ha
  have hMem : G∈A := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hSub),hGood⟩
  let g : A := ⟨G,hMem⟩
  have hgD : f g≤D := Finset.le_sup (Finset.mem_univ g)
  exact (Classical.choose_spec (hCal i g.val (hG g) X ζ ζ hX hS le_rfl
    hζ1 le_rfl hInv hζ hSmall)) j (hgD.trans hj) τ a

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
