module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualCommonPolylog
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

theorem effective_proxy_signed_physical_common_power {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) {η : ℝ} (hη : 0<η) (s : ℕ) :
    ∃ W : ℕ,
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
      let S := effectiveProxyMixedRetainedLengths n
      let hSort : ∀ e∈g.toFinset,e.1<e.2 :=
        fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
      let F (u : GraphVertex g) (x y : effectivePhysicalSpoke g u) :=
        ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,
          effectiveProxyPathCovariance (fun _ : Fin (L-2+2)=>clockMeasure)
            (effectiveLabelPathLifetimes w.val (fun x=>law x.val) (effectiveProxyFullRimLaw g u law)) t t
      (∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun x y=>D*effectivePhysicalLink g u D x y) (F u))≤
        ((n:ℝ)^(1+v+η)+2*(n:ℝ))*D*Real.exp (-U) := by
  classical
  obtain ⟨W,d,hAll⟩ := effective_proxy_signed_physical_common_actual ha haε hv hvε s
  refine ⟨W,?_⟩
  filter_upwards [hAll,effective_proxy_signed_actual_common_polylog W d s hv.le hη,
    effective_proxy_mixed_actual_phase_scale, native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hAll hP hScale hNum hn
  intro r g hg all os D Γ hHost J K hK hPr hOp hWheel hChord law hLI hLawC hLaw U hU t S hSort F
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hD : 1≤D := hNum.1
  have hD₀ : 0≤D := zero_le_one.trans hD
  have hInv := effective_proxy_independent_word_inverse_absorbs_endpoint hD hU
  have hBase := hAll r g hg hHost J K hK hPr hOp hWheel hChord law hLawC hLaw U hU
  have hPoly := hP U hU.1 (hScale U hU).1
  have HH := hBase.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPoly hD₀)
      (Real.exp_nonneg _)) _)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0≤(n:ℝ) := zero_le_one.trans hn1
  have hDQ : 1≤2*D*Real.exp (-U) := by
    have h := mul_le_mul_of_nonneg_left hInv hD₀
    rw [mul_inv_cancel₀ (zero_lt_one.trans_le hD).ne'] at h
    exact h.trans_eq (by ring)
  have hChord' : (n:ℝ)^(3/4:ℝ)≤2*(n:ℝ)*D*Real.exp (-U) := by
    calc
      _ ≤ (n:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n:ℝ) := Real.rpow_one _
      _ ≤ (n:ℝ)*(2*D*Real.exp (-U)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hDQ hn0
      _ = _ := by ring
  exact (HH.trans (add_le_add_left hChord' _)).trans_eq (by ring)

#print axioms effective_proxy_signed_physical_common_power
end
end JSP960.TrueFourCycle
