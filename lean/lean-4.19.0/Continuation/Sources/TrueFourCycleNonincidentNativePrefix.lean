module

public import TrueFourCycleNonincidentPrefixBudget
public import TrueFourCycleNonincidentConcreteHigh
public import TrueFourCycleNonincidentNativeCatalogueBudget
public import TrueFourCycleNonincidentNativeScales
public import TrueFourCycleNativeTerminalGuardProbability
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Set Filter
open JSP960.BookSingleSurvival.WitnessMass
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem clock_mass_mono_of_subset {I : Type*} {i j : Fintype I}
    {S T : Set (I→ℝ)} (h : S⊆T) :
    @PriorityClockLaw.clockMeasure I i clockMeasure S ≤
    @PriorityClockLaw.clockMeasure I j clockMeasure T := by
  rw [Subsingleton.elim i j]
  exact measure_mono h

set_option exponentiation.threshold 1520 in
/-- A deterministic rim and nonincident mask in the literal complete-host
process. No event is conditioned on the good prefix. If the observed
prefix does not realize the root/pivot, the suffix event is empty. -/
theorem eventually_nonincident_native_prefix_bound :
    ∀ᶠ n : ℕ in atTop,∀ (z : Offer) (hz : z∈physicalCompleteOffers n)
      (e f : Edge) (seed : Finset Edge) (y : ℕ) (s : ℝ) (_hs : s≤2)
      (hf : f∈faceEdges z) (hy : y∉faceVerts z) (hyE : y=e.1 ∨ y=e.2)
      (hFour : ({e.1,e.2,f.1,f.2}:Finset ℕ).card=4)
      (_hne : e≠f) (_hSeedSmall : seed.card≤7),
      let T := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let k := nativeTerminalDepth n
      let D := lowerCommonD n
      let δ := (n:ℝ)^(-nativeC4CutA)
      let p := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n) δ (lowerCommonEll n)
      let C := 1+2*D
      let θ := (1+3*(n:ℝ)^(-nativeC4CutA/4))^2*timeBudget D
      let off : OfferType T.toList×Bool := (⟨z,by simpa using hz⟩,false)
      let Q := prefixLaw T H g
      ∃ (endFacts : ∀ h : PrefixTrace H,traceGood (nativeC4Strong n) 0 g h →
          NativeTerminalEndpoint n nativeC4CutA T (host g h)),
      let A (h : PrefixTrace H) : Set (ClockWithout off→ℝ) :=
        {x | ∃ hg : traceGood (nativeC4Strong n) 0 g h,
          ∃ hLive : Eligible (host g h) z,
          ∃ he : e∈(host g h).toFinset,∃ hF : f∈(host g h).toFinset,
          ∃ hSeed : seed⊆within (faceVerts z∪{y}) (host g h).toFinset,
          let K := real_nonincident_native_config hz (endFacts h hg) hLive
            ⟨e,he⟩ ⟨f,hF⟩ hf hy hyE hSeed hFour
          nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}
      mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) A≤
        4*(n:ℝ)^(-20:ℝ)+2*(n:ℝ)^(-16:ℝ)+
        81*((1521*(k+1)^1520:ℕ):ℝ)*((k+4:ℕ):ℝ)^160*
          p^(seed.card+1)*C^1520*Real.exp (3*((n:ℝ)*p^2)*θ) := by
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_nonincident_actual_prefix_budget,
    eventually_nonincident_concrete_high δ native_c4_cut_a_pos native_c4_cut_a_pos hδ,
    eventually_nonincident_native_local_pay,eventually_nonincident_native_catalogue_budget,
    eventually_shared_c4_padded_corridor δ native_c4_cut_a_pos hδ,
    eventual_nonincident_native_scales δ native_c4_cut_a_pos hδ,
    eventually_native_c4_base_data,eventually_canonical_native_C4_handoff,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)]
    with n hBudget hHigh hPay hCat hCorr hSc hBase hPhys hInt hn
  intro z hz e f seed y s hs hf hy hyE hFour hne hSeedSmall T g H k D Δ p C θ off Q
  classical
  let ok := nativeC4Strong n
  have endFacts (h : PrefixTrace H) (hh : traceGood ok 0 g h) :
      NativeTerminalEndpoint n nativeC4CutA T (host g h) := by
    have hh' : nativeC4Strong n H (host g h) := by
      simpa only [zero_add] using native_c4_trace_endpoint ok h hh
    exact (hPhys _ hh'.1.1.1 hh'.1.2 (native_c4_wheels_restrict hh'.1.1.2)).1
  refine ⟨endFacts,?_⟩
  dsimp only
  have hcap : seed.card+3*k≤nativeTerminalWidth n := by
    unfold nativeTerminalWidth
    change seed.card+3*k≤44+12160*k
    omega
  let legal (h : PrefixTrace H) := traceGood ok 0 g h ∧ Eligible (host g h) z ∧
    e∈(host g h).toFinset ∧ f∈(host g h).toFinset ∧
    seed⊆within (faceVerts z∪{y}) (host g h).toFinset
  let build (h : PrefixTrace H) (hL : legal h) :=
    real_nonincident_native_config hz (endFacts h hL.1) hL.2.1
      ⟨e,hL.2.2.1⟩ ⟨f,hL.2.2.2.1⟩ hf hy hyE hL.2.2.2.2 hFour
  let cfg (h : PrefixTrace H) := if hh : legal h then some (build h hh) else none
  have hCfg h K (hh : cfg h=some K) : ∃ hL : legal h,K=build h hL := by
    by_cases hL : legal h
    · exact ⟨hL,(Option.some.inj (by simpa [cfg,hL] using hh)).symm⟩
    · simp [cfg,hL] at hh
  have hCatAll (h : PrefixTrace H) (K : NativeNonincidentCase _ off z (host g h) seed y n)
      (hh : cfg h=some K) :
      K.os.toFinset.card≤n^3 ∧
      (∀ e,(incidence K.os.toFinset e).card≤sharedUpperRows n) ∧
      BannedPrivateUpper (host g h) K.os k k D (3*(n:ℝ)^(-nativeC4CutA/4))
        (2+2*(19*40)) := by
    obtain ⟨hL,rfl⟩ := hCfg h K hh
    exact hCat hz (endFacts h hL.1) hL.2.1 ⟨e,hL.2.2.1⟩ ⟨f,hL.2.2.2.1⟩
      hf hy hyE hL.2.2.2.2 hFour
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm₁,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hm₁
  have hTrack := shared_c4_induced_tracker_all_caps (nativeTerminalWidth n) T g (nativeC4Base n) hBase hm
  have hCanon : ∀ u∈g.toFinset,u.1<u.2 := fun u hu=>
    ((completeInitial_mem n u.1 u.2).mp (List.mem_toFinset.mp hu)).1
  obtain ⟨hD,_,_,_,_,_,_,hWidth,_,_⟩ := hInt
  obtain ⟨hSmall,_,_⟩ := hCorr (nativeTerminalWidth n) hWidth
  obtain ⟨hp,hp₁,hDense,_,_,_,_⟩ := hSc
  have hC : 1≤C := by dsimp [C]; linarith
  have hθ : 0≤θ := by
    change 0≤(1+3*(n:ℝ)^(-nativeC4CutA/4))^2*(Real.log (1+2*D)/(2*D))
    exact mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have hSeen : ({e.1,e.2,f.1,f.2}:Finset ℕ).card≤4 := hFour.le
  have hO := hHigh off T g ok e f hne _ hSeen z seed y hTrack hCanon cfg
    (fun h K hK=>(hCatAll h K hK).1)
    (by
      intro h K hK
      obtain ⟨hL,rfl⟩ := hCfg h K hK
      exact ⟨rfl,rfl,rfl⟩)
    (fun h K hK=>(hCatAll h K hK).2.2)
  have hB := hBudget off T g ok z seed y (nativeTerminalWidth n) H
    (lowerCommonM₀ n) Δ (lowerCommonEll n) C θ (2*(n:ℝ)^(-16:ℝ)) s hs hm
    (Real.rpow_nonneg hn0.le _) (by unfold lowerCommonEll; positivity)
    hTrack hCanon hSmall hcap cfg hp hp₁ hDense hC hθ
    (fun h _ K hK=>⟨(hCatAll h K hK).1,(hCatAll h K hK).2.1⟩)
    (by simpa using hO) (by
      intro ℓ b _ _ _ c h _ K hK
      obtain ⟨hL,rfl⟩ := hCfg h K hK
      have hPay' := hPay hz (endFacts h hL.1) hL.2.1 ⟨e,hL.2.2.1⟩ ⟨f,hL.2.2.2.1⟩
        hf hy hyE hL.2.2.2.2 hFour ℓ b c
      convert hPay' using 1
      congr 3
      exact Subsingleton.elim _ _)
  refine le_trans ?_ hB
  unfold mixedClockMass
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
  apply ENNReal.toReal_mono (by dsimp only; unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
  apply clock_mass_mono_of_subset
  intro x hx
  obtain ⟨hg,hL,he,hF,hSeed,hx⟩ := hx
  let hh : legal h := ⟨hg,hL,he,hF,hSeed⟩
  exact ⟨by simpa using hg,build h hh,by simp [cfg,hh],hx⟩

end
end JSP960.TrueFourCycle
