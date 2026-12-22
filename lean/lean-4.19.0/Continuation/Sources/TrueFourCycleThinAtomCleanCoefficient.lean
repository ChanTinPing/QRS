module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCoefficientSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Apply the original near-one clock calibration to an atom-clean
retained cell, including a positive common prefix of arbitrary
retained length. Geometry enters only through the exact atlas-based
native predicate. -/
theorem off_thin_atom_clean_coefficient_at_common_depth
    (N d q J : ℕ) (G : Graph) (h X δ : ℝ)
    (hh : 0 < h) (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hDepth : q+J+1 ≤ d)
    (hSmall : 20000*((J+1:ℕ):ℝ)*X^3*δ ≤ 1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ t ∈ T, Eligible G t := fun _ ht => (mem_filter.mp ht).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    let ζ := 1200*X^3*δ
    let ρ := 9*X*δ
    let η := 20000*((J+1:ℕ):ℝ)*X^3*δ
    (∀ (τ : CutFace T) (j : ℕ), j ≥ q → ∀ (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge G) (Z : Finset Offer), Z.card ≤ 3 → ∀ s∈Icc (0:ℝ) 1,
        |(∏ b∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b s).toReal))-
          degreeGateModelQ h s| ≤ ζ*degreeGateModelQ h s) ∧
      (∀ (e : CutEdge G) (b : CutFace T), b∈C.offers e → ∀ s∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 b.1 s).toReal ≤ ρ)) →
    ∀ dial∈Icc (0:ℝ) 1, ∀ l r k : ℕ, k ≤ l → k ≤ r → l+(r-k) ≤ J →
      ∀ z∈degreeGateNativeMarkedSector N d l r k G, OffNativeRawAtomClean T d z →
      let W := degreeGateModelQ h 1*degreeGateForkMass h (l-k) (r-k) k 1
      |degreeGateNativeMarkedCoefficient N d G 1 dial z-(-1:ℝ)^(l+(r-k))*W| ≤ η*W := by
  intro T hw K C ζ ρ η hBand dial hdial l r k hkl hkr hTotal z hz hClean W
  let a := ENNReal.ofReal dial
  let : Fact (a ≤ 1) := ⟨ENNReal.ofReal_le_one.mpr hdial.2⟩
  have hTo : a.toReal=dial := ENNReal.toReal_ofReal hdial.1
  obtain ⟨hζ0,hζ1,hρ,_,hη1,hErr⟩ :=
    longInjective_actual_clock_cell_rate (J+1) k (l-k) (r-k)
      (by omega) (by omega) X δ hX hδ hSmall
  have hExp :
      Real.exp (2*((1+2*(l+(r-k)):ℕ):ℝ)*ζ) ≤
        Real.exp (2*((1+2*(k+1+(l-k)+(r-k)):ℕ):ℝ)*ζ) := by
    apply Real.exp_le_exp.mpr
    have hCast : ((1+2*(l+(r-k)):ℕ):ℝ) ≤ ((1+2*(k+1+(l-k)+(r-k)):ℕ):ℝ) := by
      exact_mod_cast (show 1+2*(l+(r-k)) ≤ 1+2*(k+1+(l-k)+(r-k)) by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCast (by norm_num)) hζ0
  have hErr' : Real.exp (2*((1+2*(l+(r-k)):ℕ):ℝ)*ζ)-1+2*ρ ≤ η := by
    change Real.exp (2*((1+2*(k+1+(l-k)+(r-k)):ℕ):ℝ)*ζ)-1+2*ρ ≤ η at hErr
    linarith only [hErr,hExp]
  have hRow (τ : CutFace T) j (hj : q ≤ j) := (hBand τ j hj a).1
  have hHit (τ : CutFace T) j (hj : q ≤ j) := (hBand τ j hj a).2
  have hPay := off_native_atom_clean_cell_relative N d q l r k G a h ζ ρ hh hζ0 hζ1 hρ
    (by omega) (by omega) hRow hHit (hErr'.trans hη1) z hz hClean
  rw [hTo] at hPay
  have hW : 0 ≤ W := by
    unfold W degreeGateModelQ
    exact mul_nonneg (Real.exp_nonneg _) (degree_gate_fork_mass_pos h hh _ _ _)
  exact hPay.trans (mul_le_mul_of_nonneg_right hErr' hW)

/-- Ready for every sufficiently large depth, for every actual
atom-clean mark at that depth. The threshold is selected before
the accepted host, pair, or dial is observed. -/
def offThinAtomCleanCoeffReady (N i : ℕ) (G : Graph) (d : ℕ) : Prop :=
  let J := longInjectiveMiddleLogCut N 10
  let h := sharedBFLD N i
  let η := 20000*((J+1:ℕ):ℝ)*((N:ℝ)^offLongRootV)^3*longInjectiveDelta N i
  ∀ dial∈Icc (0:ℝ) 1, ∀ l r k : ℕ, k ≤ l → k ≤ r → l+(r-k) ≤ J →
    ∀ z∈degreeGateNativeMarkedSector N d l r k G,
      OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d z →
      let W := degreeGateModelQ h 1*degreeGateForkMass h (l-k) (r-k) k 1
      |degreeGateNativeMarkedCoefficient N d G 1 dial z-(-1:ℝ)^(l+(r-k))*W| ≤ η*W

theorem off_thin_atom_clean_actual_coefficient_schedule (r : ℕ) :
    ∃ D : ℕ→ℕ→ℕ, ∀ᶠ N : ℕ in atTop, ∀ i G,
      offLongRootJointGuard r N i G → ∀ d≥D N i, offThinAtomCleanCoeffReady N i G d := by
  let a := offShortReleaseCutA
  let v := offLongRootV
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by norm_num [v,offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hReady : ∀ᶠ N : ℕ in atTop, ∀ i G,
      offLongRootJointGuard r N i G→∃ D,∀ d≥D,offThinAtomCleanCoeffReady N i G d := by
    filter_upwards [off_long_root_actual_clock_numbers,
      longInjective_actual_finite_all_dials ha hv haε,eventually_ge_atTop (12:ℕ)] with N hNum hWin hN
    intro i G hg
    have hOld : t4ActualGood N a i G := hg.1.2.1
    have hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G := hg.2.1.1
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let X := (N:ℝ)^v
    let J := longInjectiveMiddleLogCut N 10
    let δ := longInjectiveDelta N i
    let T := liveProposals (physicalCompleteOffers N) G
    obtain ⟨h1,hδ,hδ1,hX,hS,_,hSX,hInv,hSmall,hCal⟩ := hNum i hSharp.1
    have hh : 0<h := zero_lt_one.trans_le h1
    have hδ' : 0<δ := (one_div_pos.mpr hh).trans_le hInv
    obtain ⟨q,hq⟩ := hWin i G hOld hSharp X δ δ hX hSX le_rfl hδ1 le_rfl hInv hδ' hSmall
    obtain ⟨hReg,hHit⟩ := longInjective_actual_clock_band_price h S δ X hh hS hδ hX hSX hInv hSmall
    refine ⟨q+J+1,?_⟩
    intro d hd
    unfold offThinAtomCleanCoeffReady
    apply off_thin_atom_clean_coefficient_at_common_depth N d q J G h X δ hh hX hδ hd hCal
    intro τ j hj a hFa
    let : Fact (a≤1) := hFa
    obtain ⟨hr,hc⟩ := hq j hj τ a
    exact ⟨fun e Z hZ s hs=>(hr e Z hZ s hs).trans
      (mul_le_mul_of_nonneg_right hReg (by unfold degreeGateModelQ; positivity)),
      fun e b hb s hs=>(hc e b hb s hs).trans hHit⟩
  have hGlobal : ∀ᶠ N : ℕ in atTop,∃ D : ℕ→ℕ,∀ i G,
      offLongRootJointGuard r N i G → ∀ d≥D i,offThinAtomCleanCoeffReady N i G d := by
    filter_upwards [hReady] with N hN
    exact off_long_root_common_actual_depth N (offLongRootJointGuard r N)
      (fun i G d=>offThinAtomCleanCoeffReady N i G d) (fun i G hg=>hg.1.2.2) hN
  let D (N : ℕ) := if h : ∃ D : ℕ→ℕ,∀ i G,offLongRootJointGuard r N i G →
      ∀ d≥D i,offThinAtomCleanCoeffReady N i G d then Classical.choose h else fun _=>0
  refine ⟨D,?_⟩
  filter_upwards [hGlobal] with N h
  simpa only [D,dite_eq_left h] using Classical.choose_spec h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
