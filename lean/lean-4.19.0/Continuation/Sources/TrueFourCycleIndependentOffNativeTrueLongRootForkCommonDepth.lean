module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCoeff
public import TrueFourCycleLongInjectiveActualClockCellRate
public import TrueFourCycleLongInjectiveActualWindowCommonRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Depth is selected before observing the accepted prefix: take the
finite maximum over original-host sublists, not a different depth per
root, dial, or hypothetical modified graph. -/
theorem off_long_root_common_actual_depth
    (N : ℕ) (good : ℕ→Graph→Prop) (F : ℕ→Graph→ℕ→Prop)
    (hGood : ∀ i G,good i G→G.Sublist (physicalCompleteGraph N))
    (hReady : ∀ i G,good i G→∃ q,∀ d≥q,F i G d) :
    ∃ D : ℕ→ℕ,∀ i G,good i G→∀ d≥D i,F i G d := by
  let U := (physicalCompleteGraph N).sublists.toFinset
  let Q (i : ℕ) (G : Graph) := if h : good i G then Classical.choose (hReady i G h) else 0
  refine ⟨fun i=>U.sup (Q i),?_⟩
  intro i G hg d hd
  have hMem : G∈U := List.mem_toFinset.mpr (List.mem_sublists.mpr (hGood i G hg))
  have hD := (Finset.le_sup (f:=Q i) hMem).trans hd
  unfold Q at hD
  rw [dite_eq_left hg] at hD
  exact Classical.choose_spec (hReady i G hg) d hD

/-- Plug the actual finite all-dial regular/marked fields into the
literal long empty-trunk roster; the total positive arm length is
at most J, while the donated common knob is allowed length J+1. -/
theorem off_long_root_actual_coefficient_at_common_depth
    (N _i d q L J : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (h X δ : ℝ) (hh : 0<h) (hX : 1≤X) (hδ : 0≤δ) (hDepth : q+J+1≤d)
    (hSmall : 20000*((J+1:ℕ):ℝ)*X^3*δ≤1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    let ζ := 1200*X^3*δ
    let ρ := 9*X*δ
    let η := 20000*((J+1:ℕ):ℝ)*X^3*δ
    (∀ (τ : CutFace T), ∀ j ≥ q,∀ (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ s∈Icc (0:ℝ) 1,
        |(∏ b∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b s).toReal))-
          degreeGateModelQ h s|≤ζ*degreeGateModelQ h s) ∧
      (∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b.1 s).toReal≤ρ)) →
    ∀ dial∈Icc (0:ℝ) 1,∀ p∈offNativeRootForkLongLengths J L,
      ∀ z∈offNativeTrueLongRootForkRoster N d L p.1 p.2 G base,
        |degreeGateNativeMarkedCoefficient N d G 1 dial z-
          (-1:ℝ)^(p.1+p.2)*(degreeGateModelQ h 1*degreeGateForkMass h p.1 p.2 0 1)|≤
          η*(degreeGateModelQ h 1*degreeGateForkMass h p.1 p.2 0 1) := by
  intro T hw K C ζ ρ η hBand dial hdial p hp z hz
  let a := ENNReal.ofReal dial
  have ha : a≤1 := by unfold a; exact ENNReal.ofReal_le_one.mpr hdial.2
  let : Fact (a≤1) := ⟨ha⟩
  have hTo : a.toReal=dial := ENNReal.toReal_ofReal hdial.1
  have hTotal : p.1+p.2≤J := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨hζ0,hζ1,hρ,_hη0,hη1,hErr⟩ :=
    longInjective_actual_clock_cell_rate (J+1) 0 p.1 p.2 (by omega) (by omega) X δ hX hδ hSmall
  have hRow (τ : CutFace T) j (hj : q≤j) := (hBand τ j hj a).1
  have hHit (τ : CutFace T) j (hj : q≤j) := (hBand τ j hj a).2
  have hErr' : Real.exp (2*((1+2*(p.1+p.2):ℕ):ℝ)*ζ)-1+2*ρ≤η := by
    refine le_trans ?_ hErr
    refine add_le_add ?_ le_rfl
    refine sub_le_sub ?_ le_rfl
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hζ0
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Nat.cast_le.mpr (by omega)
  have hPay := off_native_true_long_root_actual_coefficient_price N d q L p.1 p.2 G base hG a
    h ζ ρ hh hζ0 hζ1 hρ (by omega) (by omega) hRow hHit (hErr'.trans hη1) z hz
  rw [hTo] at hPay
  have hV : 0≤degreeGateModelQ h 1*degreeGateForkMass h p.1 p.2 0 1 := by
    rw [degreeGateForkMass,degree_gate_chain_mass_closed h hh _ _ (by norm_num),
      degree_gate_chain_mass_closed h hh _ _ (by norm_num)]
    unfold degreeGateModelQ degreeGatePriorityPrimitive
    have hx : 0≤Real.log (1+2*h*1) := Real.log_nonneg (by linarith)
    positivity
  exact hPay.trans (mul_le_mul_of_nonneg_right hErr' hV)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
