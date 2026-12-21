module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualRetainedError
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRawNumericFold
public import TrueFourCycleEffectiveSignedResourceProxyTetraAllNativeSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 800000 in
/-- All physical pieces of the equal-time source with its sole
remaining signed analytic input exposed on the induced common
path matrix. The exact real active/neutral source is unchanged.
This theorem does not claim the common induced matrix bound. -/
theorem effective_proxy_signed_actual_from_common {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      ∀ hHost : NativeTerminalEndpoint n a all g,
      NativeTerminalEndpoint n nativeC4CutA all g →
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (J S₀ : ℕ) (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        EffectiveProxyPhysicalOperatorPackage g D n J S₀ (effectiveProxyPrivateClampedRatio Γ K D) →
        (∀ k<S₀,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) →
        ((effectiveProxyTetraOccupiedTuples n T g).card:ℝ)≤(n:ℝ)^v*(n:ℝ)*D^3 →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      ∀ u∈Icc 0 (degreeGateNormHorizon D),
      let t := effectiveLinkPhysicalTime D u
      let S := effectiveProxyMixedRetainedLengths n
      let hSort : ∀ e∈g.toFinset,e.1<e.2 :=
        fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
      let E (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
        ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,
          effectiveProxyPathCovariance (fun _ : Fin (L-2+2)=>clockMeasure)
            (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t t
      let P := (4*effectiveProxyNativeShortCoefficient+4)*(1+Real.log (n:ℝ))^4
      let X := P*(4*(1+(S₀:ℝ)*10^S₀))*(n:ℝ)^v*(n:ℝ)*D
      let Y := (n:ℝ)^v*(n:ℝ)
      ∀ H : ℝ,
        (∑ u : GraphVertex g,effectiveOccupiedAbs
          (fun x y=>D*effectivePhysicalLink g u D x y) (E u))≤H*D*Real.exp (-u) →
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t t|)≤
          (4*H+12*(S.card:ℝ)*X/D+5376*Y+9)*D*(Real.exp (-u))^2) ∧
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h t|)≤
          (H+3*(S.card:ℝ)*X/D+1536*Y+9)*D*Real.exp (-u)) := by
  classical
  filter_upwards [effective_proxy_signed_actual_retained_error ha haε hv hvε,
    effective_proxy_mixed_retained_tail 1,effective_proxy_tetra_actual_all_slots,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hKeep hTail hTet hNum hn
  intro r h g all hG hGood hHost hHost₄ T D os Γ J S₀ K hK hPr hOp hWheel hK₄ law hInst hLaw u hu t S hSort E P X Y H hE
  letI : ∀ e,IsProbabilityMeasure (law e) := hInst
  have hD : 1≤D := hNum.1
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have ht := effective_proxy_phase_in_closed_unit hD₀ hu
  let Q := Real.exp (-u)
  have hQ : 0≤Q := Real.exp_nonneg _
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let ρA (j : Fin 2) (_ : T) (i : Fin 3) := effectiveProxyActualActiveOrientation i (decide (j.val=1))
  let ρN (_ : T) (i : Fin 3) := effectiveProxyActualNeutralOrientation i
  let A (j : Fin 2) (L : ℕ) (q : CutFace T) (i : Fin 3) :=
    effectiveProxyActualActiveBranch n q.val i j h L t t
  let B (j : Fin 2) (L : ℕ) (q : CutFace T) (i : Fin 3) :=
    effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j) false law t t q i
  let C (L : ℕ) (q : CutFace T) (i : Fin 3) :=
    effectiveProxyActualNeutralBranch n q.val i h L t
  let F (L : ℕ) (q : CutFace T) (i : Fin 3) :=
    effectiveProxySignedChosenCommon g T hw D (L-2) hSort ρN true law t t q i
  have hDiff (L : ℕ) (hL : L∈S) :=
    hKeep r h hG hGood hHost J S₀ K hK hPr hOp hWheel law hLaw u hu L hL
  have hQeq : effectiveProxySafeProfile D t=Q := effective_proxy_safe_profile_phase hD₀ hu.1
  have hDiffA (j : Fin 2) (L : ℕ) (hL : L∈S) :
      (∑ q : CutFace T,∑ i : Fin 3,|A j L q i-B j L q i|)≤6*X*Q^2 := by
    rw [←hQeq]
    exact (hDiff L hL).1 j
  have hDiffC (L : ℕ) (hL : L∈S) :
      (∑ q : CutFace T,∑ i : Fin 3,|C L q i-F L q i|)≤3*X*Q := by
    rw [←hQeq]
    exact (hDiff L hL).2
  have hDiffTotal := effective_proxy_signed_error_length_fold S A B C F hDiffA hDiffC
  have hPhaseTail (e : CutEdge g) : offLifetimeTail (law e) t≤2*Q := by
    rw [hLaw e t ht]
    exact ((hPr.bounds u hu e).2.1).trans (by linarith only [hQ])
  have hCommon := effective_proxy_signed_common_raw_fold g T hw hD₀
    (show 0≤2*Q by positivity) hSort S law t hPhaseTail
  have hCommonA := hCommon.1.trans
    ((mul_le_mul_of_nonneg_left hE (show 0≤2*(2*Q) by positivity)).trans_eq
      (show 2*(2*Q)*(H*D*Q)=4*H*D*Q^2 by ring))
  have hCommonC := hCommon.2.trans hE
  have hLive (q : Offer) (hq : q∈T) : q.c<n :=
    hHost₄.bounded (q.b,q.c) (List.mem_toFinset.mpr ((eligible_iff_edges.mp (hw q hq)) (q.b,q.c) (by simp [Offer.edges])))
  let r₁ (q : CutFace T) (i : Fin 3) := nativeGateRootOrder q.val (nativePhysicalRoleSwap i)
  let r₂ (q : CutFace T) (i : Fin 3) := r₁ q i∘nativeNeutralRootPerm
  let hr₁ (q : CutFace T) (i : Fin 3) := native_gate_root_order_injective q.val (nativePhysicalRoleSwap i)
  let hr₂ (q : CutFace T) (i : Fin 3) := (hr₁ q i).comp nativeNeutralRootPerm.injective
  have hTetBoth := hTet h hHost₄ hLive hD₀ ((n:ℝ)^v) (by positivity) hK₄
    r₁ r₂ hr₁ hr₂ hu.1 hu.1 le_rfl rfl rfl ht ht
  have hTA :
      (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedActiveTetra n q.val i h t t|)≤5376*Y*D*Q^2 := by
    simpa only [effectiveProxyMixedActiveTetra,←Fin.sum_univ_eq_sum_range,r₁,hr₁,Y,Q,mul_assoc] using hTetBoth.1
  have hTC :
      (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedNeutralTetra n q.val i h t|)≤1536*Y*D*Q := by
    simpa only [effectiveProxyMixedNeutralTetra,←Fin.sum_univ_eq_sum_range,r₂,r₁,hr₂,hr₁,Y,Q,mul_assoc] using hTetBoth.2
  have hTailBoth := hTail h hGood t t ht ht
  have hTailB : 3*(n:ℝ)^(-1:ℝ)≤3 := by
    rw [Real.rpow_neg (by positivity : 0≤(n:ℝ)),Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) (by norm_num)).trans_eq
      (by ring)
  have hΔA : (∑ q : CutFace T,∑ i : Fin 3,|(∑ j : Fin 2,∑ L∈S,A j L q i)-
      (∑ j : Fin 2,∑ L∈S,B j L q i)|)≤12*(S.card:ℝ)*X*Q^2 :=
    hDiffTotal.1.trans_eq (by ring)
  have hΔC : (∑ q : CutFace T,∑ i : Fin 3,|(∑ L∈S,C L q i)-
      (∑ L∈S,F L q i)|)≤3*(S.card:ℝ)*X*Q :=
    hDiffTotal.2.trans_eq (by ring)
  simpa only [show (3:ℝ)*3=9 by norm_num] using effective_proxy_signed_raw_numeric_fold (T:=CutFace T)
    (fun q i=>rawProxyNativeΨ n q.val i h t t)
    (fun q i=>rawProxyNativeC n q.val i h t)
    (fun q i=>∑ j : Fin 2,∑ L∈S,A j L q i) (fun q i=>∑ L∈S,C L q i)
    (fun q i=>∑ j : Fin 2,∑ L∈S,B j L q i) (fun q i=>∑ L∈S,F L q i)
    (fun q i=>effectiveProxyMixedActiveTetra n q.val i h t t)
    (fun q i=>effectiveProxyMixedNeutralTetra n q.val i h t)
    hD hu (show (0:ℝ)≤3 by norm_num) hCommonA hCommonC hΔA hΔC hTA hTC
    (hTailBoth.1.trans hTailB) (hTailBoth.2.trans hTailB)

#print axioms effective_proxy_signed_actual_from_common
end
end JSP960.TrueFourCycle
