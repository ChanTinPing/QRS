module

public import TrueFourCycleNonincidentFiniteExpected
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Static labelled data for a single term in one live-rim group. -/
structure NativeNonincidentRimCell (n L : ℕ) where
  roots : Finset ℕ
  e : Edge
  rim : Finset Edge
  live : Finset Edge
  liveCard : live.card=L
  liveSub : live⊆rim
  rimBound : rim.card≤4
  rootLive : e∈live
  A : NativeNonincidentTemplate n roots e live
  B : NativeNonincidentTemplate n roots e live
  distinct : A.pivot≠B.pivot
  opp : Edge
  share₁ : opp∈A.pivot.edges
  share₂ : opp∈B.pivot.edges
  partner₁ : A.partner≠e
  partner₂ : B.partner≠e
  chord₁ : ∃ c∈faceEdges A.pivot,c∉rim
  chord₂ : ∃ c∈faceEdges B.pivot,c∉rim

def nativeNonincidentCellDebt {n L : ℕ} (C : NativeNonincidentRimCell n L)
    (s : ℝ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  let os := nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g)
    C.roots C.A.pivot C.B.pivot
  let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let off := os.filter fun f=>decide (f≠C.A.pivot ∧ f≠C.B.pivot)
  if C.live⊆within C.roots g.toFinset then
    |(μ {x | C.e∈(scan g (openedOrder os (forwardNamedPrio x) s)).1}).toReal-
      (μ {x | C.e∈(scan g (openedOrder off (forwardNamedPrio x) s)).1}).toReal|
  else 0

/-- Literal original prefix-law asymptotic, for any finite collection
of legitimate labelled cells. This applies in particular to the
four-factor nonincident sector, or twice that sector when recovering
the difference of clips. The cutoff s may vary arbitrarily in [0,1].
There is no tail, local independence, or survival input in the result. -/
theorem native_nonincident_literal_group_small
    (L J : ℕ) (hL : L≤4)
    (cells : ∀ n,Finset (NativeNonincidentRimCell n L))
    (hCells : ∀ n,(cells n).card≤J*n^4)
    (s p : ℕ→ℝ) (hs : ∀ n,s n≤1)
    (c ε : ℝ) (hc : 0≤c) (hε : 0<ε)
    (hp : ∀ᶠ n in atTop,0≤p n ∧ p n≤1 ∧ p n≤c*(n:ℝ)^(-(1:ℝ)/2)) :
    Tendsto (fun n=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<
          ∑ C∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt C (s n) h))) atTop (𝓝 0) := by
  classical
  let d (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
    ∑ C∈cells n,(p n)^(4-L)*nativeNonincidentCellDebt C (s n) h
  let d' n h := max 0 (d n h)
  have hEq : ∀ n,
      (fun h : PrefixTrace (lowerCommonSteps n)=>decide (ε*(n:ℝ)^(3/2:ℝ)<d n h))=
      (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<d' n h)) := by
    intro n
    funext h
    simp [d',lt_max_iff,not_lt_of_ge
      (mul_nonneg hε.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  change Tendsto (fun n=>
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide (ε*(n:ℝ)^(3/2:ℝ)<d n h))) atTop (𝓝 0)
  simp only [hEq]
  let C := 2*(J:ℝ)*(81*1521*3^(L+2)*c^(4-L)+6)
  apply actual_nonincident_rim_error_tendsto d' C ε (by positivity) hε
    (fun _ _=>le_max_left _ _) ?_
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_fixed_native_double_marginal,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ,
    native_terminal_integer_bounds,hp,eventually_ge_atTop (1:ℕ)]
    with n hPrice hSc hD hP hn
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let good := fun h : PrefixTrace (lowerCommonSteps n)=>traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h
  let q := paddedPrefixDensity (nativeTerminalWidth n) (lowerCommonSteps n) n
    (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let β := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2
  obtain ⟨hq,_,_,hPool,hQ,hK,hC⟩ := hSc
  obtain ⟨hD₀,_,_,_,_,_,_,_,_,_⟩ := hD
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hβ : β≤16 := by
    have hh : (n:ℝ)^(-nativeC4CutA/4)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [native_c4_cut_a_pos])
    have h0 : 0≤(n:ℝ)^(-nativeC4CutA/4) := Real.rpow_nonneg (by positivity) _
    dsimp [β]
    have hB : 1+3*(n:ℝ)^(-nativeC4CutA/4)≤4 := by linarith only [hh]
    nlinarith only [h0,hB]
  have hExp := nonincident_native_fixed_group_expected (cells n) Q good n L J (nativeTerminalDepth n)
    hn hL (hCells n) q (p n) c (lowerCommonD n) β hq hP.1 hP.2.1 hc
    hQ hP.2.2 (lt_of_lt_of_le zero_lt_one hD₀) hPool hβ hK hC
    (fun X h=>nativeNonincidentCellDebt X (s n) h) (by
      intro X _
      rw [show q^(L+2)=q^(X.live.card+2) by rw [X.liveCard]]
      exact hPrice X.roots X.e X.rim X.live X.liveSub X.rimBound X.rootLive
          X.A X.B X.distinct X.partner₁ X.partner₂ X.opp X.share₁ X.share₂ X.chord₁ X.chord₂
          (s n) (hs n))
  have hNonneg h : 0≤d n h := by
    unfold d
    exact Finset.sum_nonneg fun X _=>mul_nonneg (pow_nonneg hP.1 _)
      (by dsimp only [nativeNonincidentCellDebt]; split <;> positivity)
  have hRep : ∀ h,d' n h=d n h := fun h=>max_eq_right (hNonneg h)
  simp only [hRep]
  apply hExp.trans
  have hGroup : 0≤(81*1521*3^(L+2)*c^(4-L):ℝ) := by positivity
  dsimp [C]
  rw [mul_assoc (2*(J:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp₁ := mul_nonneg hGroup (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (-12:ℝ))
  have hp₂ := mul_nonneg (by norm_num : (0:ℝ)≤6)
    (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (71/50:ℝ))
  nlinarith only [hp₁,hp₂]

end
end JSP960.TrueFourCycle
