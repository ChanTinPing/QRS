module

public import TrueFourCycleActualIndependentTwoLegBudget
public import TrueFourCycleEffectiveProxyActualRankTerminalSplit
public import TrueFourCycleEffectiveSignedResourceProxyPathActualPrivateRowCap
public import TrueFourCycleIndependentTwoSidedConditionalRows
public import TerminalDegreeLateEnergyThinSameMPrefixScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CriticalQuery.FixedSample
open scoped Classical BigOperators Topology
noncomputable section

theorem physical_matrix_eq_live_scalar (n : ℕ) (g : Graph) (f : CutEdge g→ℝ) :
    twoSidePhysicalMatrix n g f=effectiveProxyLiveScalarMatrix g f := by
  ext u v
  by_cases h : u≠v ∧ canonicalEdge u.val v.val∈g
  · simp [twoSidePhysicalMatrix,effectiveProxyLiveScalarMatrix,h]
  · simp [twoSidePhysicalMatrix,effectiveProxyLiveScalarMatrix,h]

private theorem conditional_terminal_edge_in_unit (n : ℕ) (g : Graph) (e : Edge) :
    mean (suffixLaw (physicalCompleteOffers n) g)
      (fun w=>pind (e∈suffixTerminal (physicalCompleteOffers n) g w))∈Icc (0:ℝ) 1 := by
  let L := suffixLaw (physicalCompleteOffers n) g
  unfold mean
  constructor
  · exact sum_nonneg fun w hw=>mul_nonneg (L.weight_nonneg w hw) (by dsimp only [pind]; split <;> norm_num)
  · calc
      _ ≤ ∑ w∈L.outcomes,L.weight w := sum_le_sum fun w hw=>by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (show pind (e∈suffixTerminal (physicalCompleteOffers n) g w)≤1 by dsimp only [pind]; split <;> norm_num)
          (L.weight_nonneg w hw)
      _ = 1 := L.total

private theorem physical_profile_le_inverse_sqrt {D : ℝ} (hD : 0<D) :
    effectiveLinkPhysicalProfile D 1≤1/Real.sqrt D := by
  unfold effectiveLinkPhysicalProfile
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hD)
  exact Real.sqrt_le_sqrt (by nlinarith only [hD])

theorem two_leg_true_independent_on_matrix
    (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) (q : ℝ) :
    nativeIndependentOnMatrix n h q =
      signedCenter (twoSidePhysicalMatrix n (rawProxyHost n h)
        (fun e=>mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
          (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)))) q := by
  unfold nativeIndependentOnMatrix
  apply congrArg (fun M => signedCenter M q)
  apply congrArg (twoSidePhysicalMatrix n (rawProxyHost n h))
  funext e
  exact native_raw_proxy_full_at_one_is_conditional n h e.val

private theorem physical_row_data_on_native_guard {n k : ℕ} (hn : 12≤n) {g : Graph}
    (hg : degreeGateStrongPrefix n k nativeC4CutA (lowerCommonSteps n) g)
    (hζ : nativeDegreeMovingStripe n (lowerCommonSteps n)≤1) :
    let p := sharedBFLp n (lowerCommonSteps n)
    let D := lowerCommonD n
    0<p ∧ p≤1 ∧ D=(n:ℝ)*p^2 ∧
    (∀ u : Fin n,(∑ v,prefixAdjacency g u v)≤3*(n:ℝ)*p) ∧
    ∀ u v : Fin n,u≠v → signedSquare (prefixAdjacency g) u v≤2*D := by
  intro p D
  have hp := native_degree_grid_p_pos hn (le_rfl : lowerCommonSteps n≤lowerCommonSteps n)
  have hp1 : p≤1 := by
    unfold p sharedBFLp bflNoiseDensity
    have hDen : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤n by omega)
    exact (div_le_iff₀ hDen).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)])
  have hD : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hD₀ : 0≤D := by rw [hD]; unfold sharedBFLD; positivity
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hN : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  refine ⟨hp,hp1,hD,?_,?_⟩
  · intro u
    rw [prefixAdjacency_row g hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
    have hB : |(degree g u.val:ℝ)-(n:ℝ)*p|≤
        2*(n:ℝ)^(-canonicalBFLError)*((n:ℝ)*p) :=
      (lt_of_not_ge (fun H=>hg.1.1.2.2 ⟨u.val,mem_range.mpr u.isLt,le_rfl,H⟩)).le
    have hErr : (n:ℝ)^(-canonicalBFLError)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN
        (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    nlinarith only [(abs_le.mp hB).2,mul_le_mul_of_nonneg_right hErr (show 0≤(n:ℝ)*p by positivity)]
  · intro u v huv
    rw [prefixAdjacency_square g huv]
    have hRaw : |((allPairWedges (physicalCompleteOffers n) g (canonicalEdge u.val v.val)).card:ℝ)-D|≤
        nativeDegreeMovingStripe n (lowerCommonSteps n)*D := by
      rw [hD]
      exact le_of_not_gt (fun H=>hg.2 (Or.inl ⟨u,v,huv,H⟩))
    nlinarith only [(abs_le.mp hRaw).2,mul_le_mul_of_nonneg_right hζ hD₀]

set_option maxHeartbeats 1800000 in
/-- Actual patch at the original rank. Keep the three deterministic
readouts (forecast scale, row cap, and signed Gram) visible for their
probability payment on this same rank. -/
theorem actual_independent_two_leg_at_good_rank
    {v : ℝ} (hv : 0<v) (hvSafe : v≤canonicalBFLGamma/10000) (k : ℕ) :
    ∃ W : ℕ,
      Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide (effectiveProxySignedRankBad n W nativeC4CutA v ξ))) atTop (𝓝 0) ∧
      ∀ C≥0,∀ ε>0,∀ᶠ n : ℕ in atTop,∀ ξ : OriginalRank n,
        let h := t4ActualPrefixTrace n ξ
        let g := rawProxyHost n h
        let q := nativeC4PrefixPredictedDensity n ξ
        traceGood (t4ActualGood n nativeC4CutA) 0 (physicalCompleteGraph n) h →
        traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
        degreeGateStrongPrefix n k nativeC4CutA (lowerCommonSteps n) g →
        ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ →
        nativeRawProxyErrorAmount n h≤(n:ℝ)^(7/8:ℝ) →
        q≤4/Real.sqrt n →
        (∀ u : Fin n,(∑ w,nativeIndependentOnMatrix n h 0 u w)≤6*Real.sqrt n) →
        (∀ (base : Offer) (u w : Fin n),u≠w → |nativeC4LeftGram n ξ base u w|≤C*nativePrefixCenterRadius n) →
        ∀ base : Offer,
          |signedC4 (nativeIndependentOnMatrix n h q)-
            signedC4 (signedCenter (nativePrefixGradientField n g base) q)|≤ε*(n:ℝ)^(3/2:ℝ) := by
  obtain ⟨W,hRisk,hWitness⟩ := effective_proxy_actual_rank_terminal_split hv hvSafe k
  refine ⟨W,hRisk,?_⟩
  intro C hC ε hε
  have hC' : ∀ n : ℕ,0≤C*nativePrefixCenterRadius n := fun n=>mul_nonneg hC
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hw := native_moving_stripe_jet_feasible v hv hvSafe
  have hB := physical_C4_two_leg_budget hv hvSafe hC hε
  filter_upwards [hWitness,hB,hw,eventually_ge_atTop (12:ℕ)] with n hWitness hBudget hW hn
  intro ξ h g q hT hStrong hg hSafe hRaw hqUpper hRow hGram base
  let D := lowerCommonD n
  let Γ := rawProxyRefCatalog n h
  let Q := effectiveLinkPhysicalProfile D 1
  obtain ⟨K,x,hK,hPrivate,hX,hClose,hL₁,hL₂⟩ := hWitness ξ hT hStrong hg hSafe hRaw
  let r (e : RawProxyEdge n h) := mean (suffixLaw (physicalCompleteOffers n) g)
    (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) g w))
  let m (e : RawProxyEdge n h) := Γ.survive (extendMap K) e 1
  have hq0 : 0≤q := native_c4_predicted_density_nonneg n ξ (by omega)
  have hStage := hW (lowerCommonSteps n) le_rfl
  obtain ⟨hp,hp1,hDscale,hRows,hCode⟩ :=
    physical_row_data_on_native_guard hn hg hStage.2.2.2.2.1
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := hDscale
  have hD1 : 1≤D := hDval.symm ▸ hStage.1
  have hD0 := zero_lt_one.trans_le hD1
  have hQ : Q≤1/Real.sqrt D := physical_profile_le_inverse_sqrt hD0
  have hx0 (e : RawProxyEdge n h) : x e∈Set.Icc (0:ℝ) (2/Real.sqrt D) :=
    ⟨(hX e).1,(hX e).2.trans ((mul_le_mul_of_nonneg_left hQ (by norm_num)).trans_eq (by ring))⟩
  have hm0 (e : RawProxyEdge n h) : m e∈Set.Icc (0:ℝ) (2/Real.sqrt D) := by
    obtain ⟨u,hu,ht⟩ := effective_proxy_phase_surj hD0 (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by simp)
    have H := hPrivate.bounds u hu e
    have hS := effective_link_physical_profile_time D u hD0
    rw [ht] at hS H
    refine ⟨(div_pos (Real.exp_pos _) (by norm_num)).le.trans H.1,?_⟩
    refine H.2.1.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))
    unfold Q
    rw [hS]
    linarith only [Real.exp_pos (-u)]
  have hDiff (e : RawProxyEdge n h) : |x e-m e|≤D^(-3/4:ℝ) := by
    refine (hClose e).trans ((mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hD0.le _)).trans_eq ?_)
    rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hD0.le,←Real.rpow_add hD0]
    norm_num
  obtain ⟨t,ht⟩ := degree_gate_t4_good_nonempty n hn nativeC4CutA native_c4_cut_a_pos
    (lowerCommonSteps n) g hg.1
  let τ : RawProxyFace n h := ⟨t,ht⟩
  have hAlias : twoSidePhysicalMatrix n g m = nativePrefixGradientField n g base := by
    ext u w
    rw [physical_matrix_eq_live_scalar]
    exact (effective_proxy_canonical_private_is_native_gradient_field g base τ K hK u w).symm
  have hRow' (u : Fin n) :
      (∑ w,twoSidePhysicalMatrix n g r u w)≤6*Real.sqrt n := by
    have h := hRow u
    rw [two_leg_true_independent_on_matrix] at h
    simpa only [signedCenter,ite_self,sub_zero] using h
  have hGram' (u w : Fin n) (huw : u≠w) :
      let M : Matrix (Fin n) (Fin n) ℝ := signedCenter (twoSidePhysicalMatrix n g m) q
      |(M^2) u w|≤C*nativePrefixCenterRadius n := by
    rw [hAlias]
    intro M
    rw [pow_two]
    exact hGram base u w huw
  have hPay := physical_C4_two_leg_price n g r x m (show 1≤n by omega)
    hp hp1 hD1 hDscale hq0 hqUpper (hC' n)
    (fun e=>conditional_terminal_edge_in_unit n g e.val)
    hx0 hm0 hDiff hRow' hRows hCode hGram'
  dsimp only at hPay
  rw [hAlias,←two_leg_true_independent_on_matrix] at hPay
  have hSum := hBudget _ _ hL₁ hL₂
  linarith only [hPay,hSum,mul_nonneg hε.le (Real.rpow_nonneg (Nat.cast_nonneg n) (3/2:ℝ))]

#print axioms actual_independent_two_leg_at_good_rank
end
end JSP960.TrueFourCycle
