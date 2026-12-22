module

public import TrueFourCycleDirectLiteralPartners
public import TrueFourCycleDirectCellRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def directNativeQ (n : ℕ) : ℝ :=
  paddedPrefixDensity (nativeTerminalWidth n) (lowerCommonSteps n) n (lowerCommonM₀ n)
    ((n:ℝ)^(-nativeC4CutA)) (lowerCommonEll n)

def directNativeEta (n : ℕ) : ℝ := 3*(n:ℝ)^(-nativeC4CutA/4)

def directNativeDirt (n K : ℕ) : ℝ :=
  directDirtySeries n (directNativeQ n) (lowerCommonD n) (directNativeEta n) K

def directNativeNuisance (n K : ℕ) : ℝ :=
  let k := nativeTerminalDepth n
  let D := lowerCommonD n
  let q := directNativeQ n
  let θ := (1+directNativeEta n)^2*timeBudget D
  4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ)+81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
        q^(K+1)*(1+2*D)^1520*Real.exp (3*((n:ℝ)*q^2)*θ)

def directNativeGatePrice (n K : ℕ) : ℝ :=
  (directNativeQ n)^K*((1+directNativeEta n)^3*benchmark (lowerCommonD n) 1)*timeBudget (lowerCommonD n)+
    (directNativeDirt n K+(n:ℝ)^(-23:ℝ)+4*directNativeNuisance n K)

def directNativeStoppedSeedMean (n : ℕ) (V : Finset ℕ) (S : Finset Edge)
    (A : PrefixTrace (lowerCommonSteps n)→ℝ) : ℝ := by
  classical
  let G := physicalCompleteGraph n
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) G
  exact ∑ h∈Q.outcomes,Q.weight h*
    (if traceGood (nativeC4Strong n) 0 G h ∧ within V (host G h).toFinset=S then A h else 0)

theorem direct_stopped_seed_mean_mono (n : ℕ) (V : Finset ℕ) (S : Finset Edge)
    (A B : PrefixTrace (lowerCommonSteps n)→ℝ)
    (h : ∀ w, traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w →
      within V (host (physicalCompleteGraph n) w).toFinset=S → A w≤B w) :
    directNativeStoppedSeedMean n V S A≤directNativeStoppedSeedMean n V S B := by
  classical
  unfold directNativeStoppedSeedMean
  apply Finset.sum_le_sum
  intro w hw
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg w hw)
  split_ifs with hw'
  · exact h w hw'.1 hw'.2
  · exact le_rfl

theorem direct_stopped_seed_mean_add (n : ℕ) (V : Finset ℕ) (S : Finset Edge)
    (A B : PrefixTrace (lowerCommonSteps n)→ℝ) :
    directNativeStoppedSeedMean n V S (fun h=>A h+B h)=
      directNativeStoppedSeedMean n V S A+directNativeStoppedSeedMean n V S B := by
  classical
  unfold directNativeStoppedSeedMean
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  rw [←mul_add]
  split_ifs <;> simp

private theorem direct_gate_mean_nonneg (K : Finset Offer) (Z : Offer)
    (g : Graph) (e : Edge) (s : ℝ) :
    0≤rawGateMixedMean K Z g e 1 s := by
  unfold rawGateMixedMean offMixedSurvival
  apply integral_nonneg
  intro x
  unfold pind
  dsimp only
  split <;> norm_num

/-- This additional assembly layer removes the spurious need for all
three root edges to be asserted in an inactive seed. If the pinned
triangle is not contained in S its actual enabled residual is zero. -/
theorem eventually_native_one_enabled_integral :
    ∀ᶠ n : ℕ in atTop,∀ (V : Finset ℕ) (_hV : V.card≤4)
      (S : Finset Edge) (_hS : S⊆tetraNamedSeed V) (_hS₃ : 3≤S.card) (_hS₆ : S.card≤6)
      (A B Z W : Offer) (_hne : A≠B) (_hAv : faceVerts A⊆V) (_hBv : faceVerts B⊆V)
      (_hZv : faceVerts Z⊆V)
      (e f d opp : Edge)
      (_hOA : opp∈A.edges) (_hOB : opp∈B.edges) (_hAf : f∈A.edges) (_hBd : d∈B.edges)
      (_hE : Z.edges.toFinset=({e,f,d}:Finset Edge))
      (_hED : Function.Injective (![e,f,d] : Fin 3→Edge))
      (_CA : DirectCrossPrice n V A e) (_CA' : DirectCrossPrice n V A d)
      (_CB : DirectCrossPrice n V B e) (_CB' : DirectCrossPrice n V B f)
      (_hMasks : ∀ (g : Graph),((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase W).erase Z =
        (nativeNonincidentDoubleMask (suffixCatalog (physicalCompleteOffers n) g) V A B).toFinset),
      directNativeStoppedSeedMean n V S
        (fun h=>let g := host (physicalCompleteGraph n) h
          directEnabledResidual ((suffixCatalog (physicalCompleteOffers n) g).toFinset.erase W)
            Z g e 1) ≤ directNativeGatePrice n S.card := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,le_rfl⟩
  filter_upwards [eventually_direct_actual_gate_integral,native_terminal_integer_bounds,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ] with n hInt hNum hSc
  intro V hV S hS hS₃ hS₆ A B Z W hne hAv hBv hZv e f d opp hOA hOB hAf hBd hE
    hED CA CA' CB CB' hMasks
  let D := lowerCommonD n
  let q := directNativeQ n
  let η := directNativeEta n
  let full (h : PrefixTrace (lowerCommonSteps n)) := suffixCatalog (physicalCompleteOffers n) (host (physicalCompleteGraph n) h)
  let M h := rawGateMixedMean (nativeNonincidentDoubleMask (full h) V A B).toFinset
    Z (host (physicalCompleteGraph n) h) e 1
  by_cases hSub : Z.edges.toFinset⊆S
  · have hRoots (j : Fin 3) : (![e,f,d] j : Edge)∈S := by
      apply hSub
      rw [hE]
      fin_cases j <;> simp
    have hP := hInt V hV S hS hS₃ hS₆ A B Z hne hAv hBv
      e f d opp hOA hOB hAf hBd hE hRoots hED CA CA' CB CB'
    refine le_trans (direct_stopped_seed_mean_mono n V S _
      (fun h=>∫ s,M h s ∂clockMeasure) ?_) ?_
    · intro h _ _
      unfold directEnabledResidual
      dsimp only
      split
      · rw [hMasks]
        rfl
      · exact integral_nonneg (fun _=>direct_gate_mean_nonneg _ _ _ _ _)
    · exact hP
  · have hN : 0<D := lt_of_lt_of_le zero_lt_one hNum.1
    have ht : 0≤timeBudget D := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    have hB : 0≤benchmark D 1 := (benchmark_pos hN.le (by norm_num)).le
    have hq : 0≤q := hSc.1
    have hη : 0≤η := by dsimp [η,directNativeEta]; positivity
    have hNonneg : 0≤directNativeGatePrice n S.card := by
      dsimp [directNativeGatePrice,directNativeDirt,directNativeNuisance,directDirtySeries]
      positivity
    refine le_trans (direct_stopped_seed_mean_mono n V S _ (fun _=>0) ?_) ?_
    · intro h _ hExact
      unfold directEnabledResidual
      have hNot : Z∉(full h).toFinset.erase W := by
        intro hZ
        have hIn := List.mem_toFinset.mp (Finset.mem_of_mem_erase hZ)
        have hElig := c4_suffix_catalog_eligible _ _ Z hIn
        exact hSub (by
          rw [←hExact]
          exact native_pivot_faceEdges_within _ _ _ hElig hZv)
      dsimp only [full] at hNot
      simp only [ite_eq_right hNot,le_refl]
    · simpa [directNativeStoppedSeedMean] using hNonneg

end
end JSP960.TrueFourCycle
