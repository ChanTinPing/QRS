module

public import BookPrivateCavitySameMStaticObservedNativeTV
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.CodegreeMomentAssembly JSP960.CriticalQuery.FixedSample Reservoir Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1400000 in
theorem actual_sameM_uniformDeletion_C4_separation
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (hCycle : ∀ L≥3,∃ C≥0,∀ᶠ i in atTop,∀ j∈Finset.Icc 3 (2*L+2),∀ f : Fin j↪(W i⊕Bool),
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f) ≤
        C*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j)
    (Bsq : ℕ→ℝ) (γ : ℝ) (hγ : 0≤γ) (hB : ∀ i,0≤Bsq i)
    (hSpec : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (actualStaticSpectralBad (Bsq i))) atTop (𝓝 0))
    (hRate : ∀ᶠ i in atTop,Real.sqrt (Bsq i)/(staticGlobalDegreeCap (Fintype.card (W i)):ℝ)≤
      (Fintype.card (W i⊕Bool):ℝ)^(-γ))
    (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ))
    (b : ℝ) (hb : 0<b) (hb₁ : b≤1)
    (hDensity : Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i)) (fun G=>(scaledObservedDensity G-b)^2)) atTop (𝓝 0))
    (hPath : ∀ j,0<j→Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i))
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+1))^2)) atTop (𝓝 0))
    (hFresh : ∀ j,2≤j→Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i))
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+3))^2)) atTop (𝓝 0))
    (hReal : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1))
    (hBias : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=>c4BiasWindowBad G.1)) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  have hInf' : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hInf
  have hColor := actualStatic_color_window_under_true_terminal_inputs hInf' P
    (fun i=>actualPhysicalStaticMass_nonneg (W i)) (fun i=>actualPhysicalStaticMass_total (W i)) hMain
    (fun L _=>actualPhysicalStaticMass_codegree_gate hInf L) hCycle Bsq γ hγ hB hSpec hRate L₀ hL₀ b hb hb₁ hDensity hPath hFresh
  exact nativeSameM_TV_one_from_C4_windows hReal hColor hBias

end JSP960.BookPrivateCavity.SameM

