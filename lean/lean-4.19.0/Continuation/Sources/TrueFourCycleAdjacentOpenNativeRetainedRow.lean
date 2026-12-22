module

-- Source only. The four positive short debts on a literal missing-endpoint row.
public import TrueFourCycleAdjacentOpenNativeShortCell
public import TrueFourCycleAdjacentOpenShortRowSize
public import TrueFourCycleAdjacentOpenNativeAnchorErrorSplice
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory Set Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open scoped Classical BigOperators Topology
noncomputable section
local instance (g : Graph) (v : GraphVertex g) (D : ℝ) (L a b : ℕ) :
    Fintype (AdjacentAnchoredPhysicalWord g v D L a b) := by
  unfold AdjacentAnchoredPhysicalWord AdjacentOpenRealWord
  exact Fintype.ofFinite _

def adjacentOpenCommonRetainedWord {g : Graph} {u : GraphVertex g}
    (law : CutEdge g→Measure ℝ) (L : ℕ) (x : AdjacentOpenStarWord g u L) : ℝ :=
  let ν := effectiveLabelPathLifetimes x (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
  let V := effectiveProxySignedSpokePiece (fun _=>clockMeasure) ν 1 1
  let J := effectiveProxySignedFacePiece (fun _=>clockMeasure) ν 1 1
  ((V 0+V (Fin.last L))+
    (∑ j : Fin (L-1),V ⟨j.val+1,by have := j.isLt;omega⟩)+(∑ j : Fin L,J j))

def adjacentOpenCommonRetainedHead (n : ℕ) (g : Graph) (u : GraphVertex g)
    (law : CutEdge g→Measure ℝ) : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  fun a b=>∑ L∈adjacentOpenActualShortLengths n,
    ∑ x : AdjacentEndpointFunctions g u L (offEndpoint u.val a.val.val) (offEndpoint u.val b.val.val),
      adjacentOpenCommonRetainedWord law L x.val

theorem adjacent_open_positive_probe_mass_nonneg {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) :
    0≤adjacentOpenPositiveProbeMass ν t s := by
  unfold adjacentOpenPositiveProbeMass
  dsimp only
  refine sum_nonneg fun _ _=>sum_nonneg fun _ _=>add_nonneg ?_ ?_
  · exact ite_nonneg ENNReal.toReal_nonneg le_rfl
  · exact ite_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) le_rfl

theorem adjacent_open_path_covariance_le_positive_probe {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] :
    |adjacentOpenPathCovariance ν 1 1|≤adjacentOpenPositiveProbeMass ν 1 1 := by
  have h1 : (1:ℝ)∈Set.Icc (0:ℝ) 1 := by norm_num
  simpa only [add_zero,one_pow,one_mul] using
    (adjacent_open_packed_covariance_positive_all_lengths ν ν h1 h1
      (le_rfl : (0:ℝ)≤0) (fun _ _ _=>by simp only [sub_self,abs_zero,zero_mul,le_refl]))

set_option maxHeartbeats 9500000 in
/-- Native trimmed short head minus its common signed retained head.
The no-closing-edge mask is used on both sides, and the comparison
charges only one actual first spoke. -/
theorem eventually_adjacent_open_native_retained_short_rows {a v : ℝ}
    (ha : 0<a) (haη : a/4≤2*sharedCutEta) (hv : 0<v) (hvη : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ hist : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) hist
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      (∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤20) →
      let D := lowerCommonD n
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let ε := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)) (law : CutEdge g→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (law e)) ∧ (∀ e,Continuous (offLifetimeTail (law e))) ∧
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) ∧
        ∀ (hG : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
          (u : GraphVertex g) (i : effectivePhysicalSpoke g u),
          (∑ j : effectivePhysicalSpoke g u,if adjacentOpenPhysicalMissingPair g u i j then
            |adjacentOpenNativeShortPhysical hist hG hN u i j-adjacentOpenCommonRetainedHead n g u law i j|
            else 0)≤6100*(1+Real.log (n:ℝ))^10*(ε+D⁻¹) := by
  filter_upwards [eventually_adjacent_open_native_physical_short_cell_bills ha haη hv hvη,
    eventually_adjacent_open_short_same_field_static_bills ha haη hv hvη,
    eventually_adjacent_open_short_lengths_exact,eventually_adjacent_open_exact_log_square_cut,
    eventually_adjacent_open_actual_cut_scale,eventually_ge_atTop (12:ℕ)] with
      n hNative hStatic hLengths hCut hScale hn
  intro r hist g hStrong hGood hHost hTriple D os Γ ε
  obtain ⟨K,law,hK,hPriv,hProb,hCont,hLaw,hCells⟩ := hNative r hist hStrong hGood hHost
  refine ⟨K,law,hK,hPriv,hProb,hCont,hLaw,?_⟩
  intro hG hN u i
  let : ∀ e,IsProbabilityMeasure (law e) := hProb
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let I := effectivePhysicalSpoke g u
  let S := adjacentOpenActualShortLengths n
  let N := (n:ℝ)
  let U := degreeGateNormHorizon D
  let Y := 1+Real.log N
  have hN₃ : 3≤N := by unfold N; exact_mod_cast (show 3≤n by omega)
  have hN₁ : 1≤N := by linarith only [hN₃]
  have hLog : 0≤Real.log N := Real.log_nonneg hN₁
  have hD₁ : 1≤D := (native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl).1
  have hD₀ : 0<D := zero_lt_one.trans_le hD₁
  have hDN : D≤N := hScale.2.2.2.2.2.1.trans (by
    conv_rhs => rw [←Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [sharedCutEta_lower_admissible.1]))
  have hU : 0≤U := (degree_gate_normal_horizon_pos D hD₀).le
  have hUY : U≤Y := (effective_anchor_horizon_log hN₃ hD₀ hDN).trans (by unfold Y;linarith)
  have hY : 1≤Y := by unfold Y; linarith only [hLog]
  have hε : 0≤ε := hCut.2.1
  have hShort (L : ℕ) (hL : L∈S) : 0<L ∧ (L:ℝ)≤Y^2 := by
    have h0 : 2≤L := (mem_filter.mp hL).2
    exact ⟨by omega,(hCut.2.2.2 L (mem_range.mp (mem_filter.mp hL).1)).2.1⟩
  have hCard : (S.card:ℝ)≤2*Y^2 := by
    have hF : S.card≤adjacentOpenNativeLongStart n := by
      have H := card_filter_le (s:=Finset.range (adjacentOpenNativeLongStart n)) (p:=fun L=>2≤L)
      simpa only [S,adjacentOpenActualShortLengths,card_range] using H
    have hC : (S.card:ℝ)≤(adjacentOpenNativeLongStart n:ℝ) := by exact_mod_cast hF
    have hM : (adjacentOpenNativeLongStart n:ℝ)≤(Real.log N)^2+1 :=
      (Nat.ceil_lt_add_one (sq_nonneg (Real.log N))).le
    exact (hC.trans hM).trans (by unfold Y; nlinarith only [hLog,sq_nonneg (Real.log N)])
  let ν (L : ℕ) (x : AdjacentOpenStarWord g u L) :=
    effectiveLabelPathLifetimes x (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
  let P (L : ℕ) (x : AdjacentOpenStarWord g u L) := adjacentOpenPositiveProbeMass (ν L x) 1 1
  let R (L : ℕ) (x : AdjacentOpenStarWord g u L) := (20*(2*(L:ℝ)+1)*ε)*P L x
  let C (L : ℕ) (x : AdjacentOpenStarWord g u L) :=
    effectiveProxySignedIndepOverlap (fun _=>clockMeasure) (ν L x) 1 1
  let F (L : ℕ) (x : AdjacentOpenStarWord g u L) := R L x+
    (if ¬Function.Injective x then P L x else 0)+
    (if Function.Injective x ∧ adjacentOpenPhysicalChord x then P L x else 0)+|C L x|
  have hP (L : ℕ) (x : AdjacentOpenStarWord g u L) : 0≤P L x :=
    adjacent_open_positive_probe_mass_nonneg (ν L x) 1 1
  have hR (L : ℕ) (x : AdjacentOpenStarWord g u L) : 0≤R L x := by
    unfold R
    exact mul_nonneg (by positivity) (hP L x)
  have hCov (L : ℕ) (_ : L∈S) (x : AdjacentOpenStarWord g u L) :
      |adjacentOpenPathCovariance (ν L x) 1 1|≤P L x := by
    let : ∀ k,IsProbabilityMeasure (ν L x k) := by intro k; cases k <;> infer_instance
    exact adjacent_open_path_covariance_le_positive_probe (ν L x)
  have hRow := adjacent_open_retained_row_debt g u hD₀.ne' hG law 1 1 S
    (fun L hL=>(hShort L hL).1) i (adjacentOpenPhysicalMissingPair g u i)
    (fun _j L x=>adjacentOpenNativePhysicalShortCell hist hG hN u i _j L x)
    P R hP hR hCov (fun j hj L hL x=>hCells hG hN u i j hj.1 hj.2 L hL x)
  have hEq (j : I) : (if adjacentOpenPhysicalMissingPair g u i j then
      |adjacentOpenNativeShortPhysical hist hG hN u i j-adjacentOpenCommonRetainedHead n g u law i j|
      else 0) =
      if adjacentOpenPhysicalMissingPair g u i j then
        |(∑ L∈S,∑ x,adjacentOpenNativePhysicalShortCell (D:=D) hist hG hN u i j L x)-
          adjacentOpenCommonRetainedHead n g u law i j| else 0 := by
    by_cases hj : adjacentOpenPhysicalMissingPair g u i j
    · rw [ite_eq_left hj,ite_eq_left hj,adjacent_open_actual_short_head_physical_sum hD₀.ne' hist hG hN hLengths u i j hj.1]
    · rw [ite_eq_right hj,ite_eq_right hj]
  simp_rw [hEq]
  let W (L : ℕ) (x : Fin L→I) : AdjacentOpenStarWord g u L := Fin.cons i x
  have hh : _ ≤ ∑ L∈S,∑ x : Fin L→I,F L (W L x) := hRow
  refine hh.trans ((sum_le_sum ?_).trans
    (adjacent_open_common_short_debt_size hD₁ hU hUY hY hε S
      (fun L hL=>(hShort L hL).2) hCard))
  intro L hL
  have hb := hStatic r g hStrong hHost hTriple K hK law hProb hLaw u i L
    (hShort L hL).1 (hShort L hL).2
  dsimp only at hb
  have hPsum : (∑ x : Fin L→I,P L (W L x))≤2*adjacentOpenCommonShortBill D U L := hb.1
  have hBsum : (∑ x : Fin L→I,if ¬Function.Injective (W L x) then P L (W L x) else 0)+
      (∑ x : Fin L→I,if Function.Injective (W L x) ∧ adjacentOpenPhysicalChord (W L x)
        then P L (W L x) else 0)≤
      adjacentOpenCommonShortBill D U L*(42*((L+1:ℕ):ℝ)^2)/D := by
    simpa only [adjacentOpenPhysicalChord,List.mem_toFinset] using! hb.2.1
  have hCsum : (∑ x : Fin L→I,|C L (W L x)|)≤8/D := hb.2.2
  unfold adjacentOpenCommonShortDebt
  simp only [F,R,sum_add_distrib,←mul_sum]
  have hT := mul_le_mul_of_nonneg_left hPsum (show 0≤20*(2*(L:ℝ)+1)*ε by positivity)
  linarith only [hT,hBsum,hCsum]

#print axioms eventually_adjacent_open_native_retained_short_rows
end
end JSP960.TrueFourCycle
