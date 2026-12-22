module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalFiveBills
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualLongProduction
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualHeadCost
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualIndependentCost
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualSelectedRepeat
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualSelectedChord
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedChordFold
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRetainedCostPoly
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualRetainedError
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

set_option maxHeartbeats 9000000 in
/-- The actual retained occupied covariance, with all five costs proved on
the same accepted host. Only environment gates remain in the statement;
no quantitative common-law covariance estimate is an input. -/
theorem effective_proxy_signed_physical_common_actual {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (s : ℕ) :
    ∃ W d : ℕ,
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ hHost : NativeTerminalEndpoint n a all g,
      ∀ (J : ℕ) (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        EffectiveProxyPhysicalOperatorPackage g D n J s (effectiveProxyPrivateClampedRatio Γ K D) →
        (∀ k < max s W,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) →
        (∑ k∈effectiveProxySignedActualChordIndices n,effectiveProxyActualChordEnvelope n k g)≤(n:ℝ)^(3/4:ℝ) →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e,Continuous (offLifetimeTail (law e))) →
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),
      let t := effectiveLinkPhysicalTime D U
      let c := effectiveProxyNativeShortCoefficient
      let Z := 1+20*Real.log (n:ℝ)
      let X := 1+(s:ℝ)*10^s
      let Y := (n:ℝ)^(1+v)
      let S := effectiveProxyMixedRetainedLengths n
      let hSort : ∀ e∈g.toFinset,e.1<e.2 :=
        fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
      let F (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
        ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,
          effectiveProxyPathCovariance (fun _ : Fin (L-2+2)=>clockMeasure)
            (effectiveLabelPathLifetimes w.val (fun x=>law x.val) (effectiveProxyFullRimLaw g u law)) t t
      let A := (4*(W:ℝ)+10)*Z^W*Y
      let B := (32*X)*Y
      let C := (8*c+4)*c^2*(4*X)*Z^8*(n:ℝ)
      let H := 4*Y+8*((n:ℝ)*16*(1+(d:ℝ)*10^d)*(U^d/(d.factorial:ℝ))*U)
      (∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun x y=>D*effectivePhysicalLink g u D x y) (F u))≤
        (H+c*Z^2*(A+B+C))*D*Real.exp (-U)+(n:ℝ)^(3/4:ℝ) := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  obtain ⟨d₀,d₁,d₂,d,hd₀,hd₁,hd₂,hLong⟩ :=
    effective_proxy_signed_actual_long_production ha haε hv hvε s
  let W := 2*max d₀ (max d₁ d₂)+3
  refine ⟨W,d,?_⟩
  filter_upwards [hLong,effective_proxy_actual_retained_near_unit ha haε hv hvε hc,
    effective_proxy_signed_actual_selected_repeat ha hc,
    effective_proxy_signed_actual_independent_cost ha hc hv.le,
    effective_proxy_mixed_actual_phase_scale,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hLong hBand hRepeat hIndep hUScale hNum hn
  intro r g hg all os D Γ hHost J K hK hPr hOp hWheel hChord law hLI hLawC hLaw
    U hU t c' Z X Y S hSort F A B C H
  let : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hD : 1≤D := hNum.1
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hLog := Real.log_nonneg hn1
  have hZ : 1≤Z := by unfold Z; linarith
  have hlZ : 1+Real.log (n:ℝ)≤Z := by unfold Z; linarith
  have hUZ : U≤Z := (hUScale U hU).1.trans (by unfold Z; linarith)
  have hQ := Real.exp_nonneg (-U)
  have hDY : 0≤D*Real.exp (-U) := mul_nonneg hD₀.le hQ
  have hY : Y=(n:ℝ)^v*(n:ℝ) := by unfold Y; rw [Real.rpow_add hn0,Real.rpow_one,mul_comm]
  obtain ⟨κ,hκ,hκQ,hκL⟩ := hBand r g hg K hK
  have hTail (e : CutEdge g) (z : ℝ) (hz : z∈Icc (0:ℝ) 1) :
      offLifetimeTail (law e) z≤κ*effectiveProxySafeProfile D z := by
    rw [hLaw e z hz]
    exact hκQ e z hz
  have hSq : (1+Real.log (n:ℝ))^2≤Z^2 := pow_le_pow_left₀ (by linarith) hlZ 2
  have hCard : (S.card:ℝ)≤c*Z^2 :=
    (effective_proxy_mixed_retained_size hn).1.trans (mul_le_mul_of_nonneg_left hSq hc)
  have hPower (L : ℕ) (hL : L∈S) : κ^(2*(L-2+2)+1:ℕ)≤2 := by
    obtain ⟨k,hEq,_,_,hSize⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
    subst L
    simpa only [Nat.add_sub_cancel] using
      hκL (k+2) (show ((k+2:ℕ):ℝ)≤c*(1+Real.log (n:ℝ))^2 from by linarith only [hSize])
  have hκ₂ : κ≤2 := by
    have hp := hκL 0 (by simp only [Nat.cast_zero]; exact mul_nonneg hc (sq_nonneg _))
    simpa only [Nat.mul_zero,zero_add,pow_one] using hp
  let T := liveProposals all g
  let eL (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
    ∑ L∈S,∑ w : {w : Fin (L-2+3)→effectivePhysicalSpoke g u // w 0=x ∧ w (Fin.last (L-2+2))=y},
      effectiveProxySignedWordCut false d₀ d₁ d₂ (fun _ : Fin (L-2+2)=>clockMeasure)
        (effectiveLabelPathLifetimes w.val (fun x=>law x.val) (effectiveProxyFullRimLaw g u law)) t t
  have hCat (Q : Finset Offer) (hQeq : Q=T) (hOk : ∀ q∈Q,Eligible g q) :
      let G := physicalCatalog g Q hOk
      ∀ K' : C(ClockWindow,(CutEdge g×CutFace Q)→ℝ),
        Tendsto G.depthMap atTop (𝓝 K')→
        EffectiveProxyPrivateData G (extendMap K') D→
        (∀ e z,z∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) z=G.survive (extendMap K') e z)→
        (∑ u : GraphVertex g,effectiveOccupiedAbs
          (fun x y=>D*effectivePhysicalLink g u D x y) (eL u))≤H*D*Real.exp (-U) := by
    subst Q
    intro G K' hK' hPr' hLaw'
    exact hLong r g hg K' hK' hPr' law hLawC hLaw' U hU
  have hLongMass := hCat os.toFinset (by simp [os,T,all,suffixCatalog])
    (fun _ hq=>suffixCatalog_eligible _ _ _ hq) K hK hPr hLaw
  let bC (L : ℕ) := effectiveProxyActualChordEnvelope n (L-2) g
  have hFive :=
    effective_proxy_signed_physical_common_five_bills (t:=t) hD₀ hSort S d₀ d₁ d₂ law
      (fun _=>A*D*Real.exp (-U)) (fun _=>B*D*Real.exp (-U))
      (fun _=>C*D*Real.exp (-U)) bC (H*D*Real.exp (-U))
  have hShortW (k : ℕ) (hk : k+2<W) := hWheel k (show k < max s W from by omega)
  have hSmallW (k : ℕ) (hk : k+2<s) := hWheel k (show k < max s W from by omega)
  have hE := hFive
    (fun L hL u w => by
      let k := L-2
      let A' := (univ : Finset (Fin (k+3))).filter (fun j=>¬effectiveProxySpokeIndexHead (k+2) d₀ d₂ j)
      let B' := (univ : Finset (Fin (k+2))).filter (fun j=>¬effectiveProxyFaceIndexHead (k+2) d₁ j)
      simpa only [effectiveProxySignedWordCut,Bool.false_eq_true,ite_false,k,A',B'] using
        (effective_proxy_signed_selected_physical_word u hD hU hκ (show 0<k+2 by omega)
          (hPower L hL) law hTail w A' B').2.2)
    hLongMass
    (fun L hL => by
      have hp := hPower L hL
      obtain ⟨k,hEq,_,_,hSize⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
      subst L
      simp only [Nat.add_sub_cancel] at hp ⊢
      have H := effective_proxy_signed_short_selected_cost hD hU hκ
        n k d₀ d₁ d₂ hp law hTail hSort hHost.bounded (show 0≤Y by positivity)
        (fun hh=>by rw [hY]; exact hShortW k hh)
      refine H.trans ?_
      split
      next hh =>
        have hX := (effective_proxy_signed_retained_cost_poly hZ hU.1 hUZ hD hc W s (k+2)
          (hSize.trans (mul_le_mul_of_nonneg_left hSq hc))).1
        rw [ite_eq_left hh] at hX
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hX (show 0≤Y by positivity)) hD₀.le) hQ
      next _ => positivity)
    (fun L hL => by
      have hp := hPower L hL
      obtain ⟨k,hEq,_,_,hSize⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
      subst L
      simp only [Nat.add_sub_cancel] at hp ⊢
      exact hIndep g all (CutFace os.toFinset) Γ K J s hD hHost hPr hOp k
        (by push_cast at hSize; linarith only [hSize]) (hSmallW k) U hU κ hκ hp law hTail)
    (fun L hL => by
      have hp := hPower L hL
      obtain ⟨k,hEq,_,_,hSize⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
      subst L
      simp only [Nat.add_sub_cancel] at hp ⊢
      have H := hRepeat g all (CutFace os.toFinset) Γ K J s hD hHost hPr hOp
        (k+2) (by omega) hSize d₀ d₁ d₂ hd₀ hd₁ hd₂ U hU κ hκ hp law hTail
      refine H.trans ?_
      have hRep := (effective_proxy_signed_retained_cost_poly hZ hU.1 hUZ hD hc W s (k+2)
        (hSize.trans (mul_le_mul_of_nonneg_left hSq hc))).2
      have H' := mul_le_mul_of_nonneg_left hRep hn0.le
      have H'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' hD₀.le) hQ
      calc
        _ ≤ (n:ℝ)*(((8*c+4)*c^2*(4*(1+(s:ℝ)*10^s)))*Z^8)*D*Real.exp (-U) := by
          convert H'' using 1; ring
        _ = _ := by unfold C X; ring)
    (fun L hL => by
      exact effective_proxy_signed_actual_selected_chord hD hU hκ hκ₂
        n (L-2) d₀ d₁ d₂ rfl (hPower L hL) law hTail hSort hHost.bounded)
  have hChord' : (∑ L∈S,bC L)≤(n:ℝ)^(3/4:ℝ) := by
    unfold bC
    rw [effective_proxy_signed_retained_chord_fold hn g]
    exact hChord
  have hABC : 0≤A+B+C := by unfold A B C X Y; positivity
  have hPart := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCard hABC) hDY
  refine hE.trans ?_
  simp only [sum_const,nsmul_eq_mul]
  unfold c at hPart
  unfold c'
  linear_combination hPart + hChord'

#print axioms effective_proxy_signed_physical_common_actual
end
end JSP960.TrueFourCycle
