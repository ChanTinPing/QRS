module


public import BookPrivateCavitySameMStaticObservedConditionalColor
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir JSP960.CriticalQuery.FixedSample
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def actualStaticSpectralBad {k : ℕ} (Bsq : ℝ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (¬forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) Bsq)

noncomputable def actualStaticSpectralKeep {k : ℕ} (L : ℕ) (Bsq : ℝ) (G : StaticParityGraphType V k) : Bool :=
  actualStaticFullKeep L G && !actualStaticSpectralBad Bsq G

theorem actualStaticSpectralKeep_spec {k : ℕ} (L : ℕ) (Bsq : ℝ) (G : StaticParityGraphType V k)
    (hG : actualStaticSpectralKeep L Bsq G=true) :
    actualStaticFullKeep L G=true ∧
      forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) Bsq := by
  classical
  have h := Bool.and_eq_true_iff.mp hG
  refine ⟨h.1,?_⟩
  have h' : actualStaticSpectralBad Bsq G=false := by simpa only [Bool.not_eq_true'] using h.2
  simpa only [actualStaticSpectralBad,decide_eq_false_iff_not,not_not] using h'

theorem actualStaticSpectralKeep_loss {k : ℕ} (L : ℕ) (Bsq : ℝ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) :
    weightedTest (staticCommonMass P) (fun G=> !actualStaticSpectralKeep L Bsq G) ≤
      weightedTest (staticCommonMass P) (fun G=> !actualStaticFullKeep L G) +
      weightedTest P (actualStaticSpectralBad Bsq) := by
  classical
  unfold weightedTest
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  let c := staticCommonMass P G
  let p := P G
  let g := actualStaticFullKeep L G
  let b := actualStaticSpectralBad Bsq G
  have hc : 0≤c := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hcp : c≤p := min_le_left _ _
  have hp : 0≤p := hP G
  change (if !(g && !b) then c else 0)≤(if !g then c else 0)+(if b then p else 0)
  cases g <;> cases b <;> simp <;> linarith

set_option maxHeartbeats 850000 in
theorem actualStaticSpectralKeep_loss_tends_zero
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1) (L : ℕ) (Bsq : ℕ→ℝ)
    (hMain : Tendsto (fun i=>weightedTest (P i) (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (hCode : Tendsto (fun i=>weightedTest (P i) (fun G=> !actualStaticFormalCodegreeCap L G)) atTop (𝓝 0))
    (hSpec : Tendsto (fun i=>weightedTest (P i) (actualStaticSpectralBad (Bsq i))) atTop (𝓝 0))
    (C : ℝ) (hC : 0≤C)
    (hCycle : ∀ᶠ i in atTop,∀ j∈Finset.Icc 3 (2*L+2),∀ f : Fin j↪(W i⊕Bool),
      weightedTest (P i) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f) ≤
        C*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j) :
    Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=> !actualStaticSpectralKeep L (Bsq i) G))
      atTop (𝓝 0) := by
  classical
  let n (i : ℕ) : ℝ := Fintype.card (W i)
  have h61 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<61)).comp hInf).const_mul
    (4*(4*(200*Real.exp 4)*(13/10)))
  have h1 := hInf.const_div_atTop (4*(200*Real.exp 4)*forestMomentConst 384)
  have h32 := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp hInf).const_mul
    (16*(200*Real.exp 4)*singleSeedMomentConst 128)
  have h16 := (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hInf).const_div_atTop C).const_mul
    ((Finset.Icc 3 (2*L+2)).card:ℝ)
  have hh := (((((hMain.add h61).add h1).add h32).add hCode).add h16).add hSpec
  simp only [mul_zero,add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards with i
    unfold weightedTest
    apply Finset.sum_nonneg
    intro G _
    split
    · exact le_min (hP i G) (uniformMatchingSection_nonneg staticGraphEdgeCount _ (hP i) _)
    · exact le_rfl
  · filter_upwards [fullKeep_loss_eventually hInf P hP hMass L C hC hCycle] with i hi
    simpa only [neg_div] using! (actualStaticSpectralKeep_loss L (Bsq i) (P i) (hP i)).trans (add_le_add_left hi _)

set_option maxHeartbeats 1400000 in
theorem actualStatic_color_window_under_true_terminal_inputs
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G=1)
    (hMain : Tendsto (fun i=>weightedTest (P i) (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (hCode : ∀ L≥3,Tendsto (fun i=>weightedTest (P i) (fun G=> !actualStaticFormalCodegreeCap L G)) atTop (𝓝 0))
    (hCycle : ∀ L≥3,∃ C≥0,∀ᶠ i in atTop,∀ j∈Finset.Icc 3 (2*L+2),∀ f : Fin j↪(W i⊕Bool),
      weightedTest (P i) (fun G=>closedCycleInjectionB (fullNeighbors G.1) f) ≤
        C*((staticGlobalDegreeCap (Fintype.card (W i)):ℝ)/(Fintype.card (W i⊕Bool):ℝ))^j)
    (Bsq : ℕ→ℝ) (γ : ℝ) (hγ : 0≤γ) (hB : ∀ i,0≤Bsq i)
    (hSpec : Tendsto (fun i=>weightedTest (P i) (actualStaticSpectralBad (Bsq i))) atTop (𝓝 0))
    (hRate : ∀ᶠ i in atTop,Real.sqrt (Bsq i)/(staticGlobalDegreeCap (Fintype.card (W i)):ℝ)≤
      (Fintype.card (W i⊕Bool):ℝ)^(-γ))
    (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ))
    (b : ℝ) (hb : 0<b) (hb₁ : b≤1)
    (hDensity : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(scaledObservedDensity G-b)^2)) atTop (𝓝 0))
    (hPath : ∀ j,0<j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+1))^2)) atTop (𝓝 0))
    (hFresh : ∀ j,2≤j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+3))^2)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=>c4StaticWindowBad G.1)) atTop (𝓝 0) := by
  refine actualStatic_color_window_from_true_moments hInf P hP hMass
    (fun i L G=>actualStaticSpectralKeep L (Bsq i) G)
    (fun i L G h=>(actualStaticSpectralKeep_spec L (Bsq i) G h).1) ?_
    Bsq γ hγ hB (fun i L G h=>(actualStaticSpectralKeep_spec L (Bsq i) G h).2)
    hRate L₀ hL₀ b hb hb₁ hDensity hPath hFresh
  intro L hL
  obtain ⟨C,hC,hCy⟩ := hCycle L hL
  exact actualStaticSpectralKeep_loss_tends_zero hInf P hP (fun i=>(hMass i).le) L Bsq hMain
    (hCode L hL) hSpec C hC hCy

end JSP960.BookPrivateCavity.SameM

