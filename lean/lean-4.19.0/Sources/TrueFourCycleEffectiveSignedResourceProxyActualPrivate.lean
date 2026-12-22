module

public import TrueFourCycleEffectiveSignedResourceProxyPrivateBand
public import TrueFourCycleEffectiveSignedResourceNativeWeight
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 7500000 in
theorem effective_proxy_actual_private_inputs {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let S := degreeGateNormHorizon D
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto C.depthMap atTop (𝓝 K) ∧ C.pairedOnUnit (extendMap K) ∧
        0<D ∧ 0<S ∧
        ∀ u∈Set.Icc 0 S,∀ e,
          let t := degreeGateTime D u
          let Q := Real.exp (-u)
          let m := C.survive (extendMap K) e t
          (31/32)*Q≤ m ∧ m≤(32/31)*Q ∧
          (∀ q,0≤effectiveProxyPrivateHistory C (extendMap K) t e q ∧
            effectiveProxyPrivateHistory C (extendMap K) t e q≤1/16 ∧
            0<C.omit (extendMap K) e q t ∧ C.omit (extendMap K) e q t≤2*Q) ∧
          (∀ q∈C.offers e,0≤effectiveResourceClampedWeight C K D u e q/D) ∧
          (∑ q∈C.offers e,effectiveResourceClampedWeight C K D u e q/D)≤21/20 := by
  filter_upwards [effective_resource_native_weight ha haε hv hvε,
    effective_core_actual_old_hit_log ha haε hv hvε,effective_core_physical_numbers hv hvε]
    with N hW hL hNum
  intro r i g hg D S T hw C
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  let X := (N:ℝ)^v
  let ζ := nativeDegreeMovingStripe N i
  let δ := 2200*X^3*ζ
  obtain ⟨hD,hX,hS₀,hSX,hδ,hTiny,hStripe,_⟩ := hNum i hi
  change 0<D at hD
  change 1≤X at hX
  change 0≤S at hS₀
  change S≤X at hSX
  change 0≤δ at hδ
  change X^5/D≤1/10^12 at hTiny
  have hS : 0<S := degree_gate_normal_horizon_pos D hD
  have hδsmall : δ≤1/1000 := by
    have hT := mul_le_mul_of_nonneg_right (show (1:ℝ)≤X^2 by nlinarith [sq_nonneg (X-1)]) hδ
    change X^2*δ≤1/1000 at hStripe
    nlinarith only [hT,hStripe]
  have hζ₀ : 0≤ζ := by
    have hPos : 0<2200*X^3 := by positivity
    exact nonneg_of_mul_nonneg_right (show 0≤(2200*X^3)*ζ from hδ) hPos
  have hζsmall : ζ≤1/1000 := by
    have H : (1:ℝ)≤2200*X^3 := by
      have hx : (1:ℝ)≤X^3 := one_le_pow₀ hX
      nlinarith only [hx]
    have H' : ζ≤δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right H hζ₀
    exact H'.trans hδsmall
  have hLg : 500*X^3*ζ≤1/32 := by
    change 2200*X^3*ζ≤1/1000 at hδsmall
    linarith
  have hJbound : 8*S/D≤1/16 := by
    have hx : X≤X^5 := by simpa using pow_le_pow_right₀ hX (show (1:ℕ)≤5 by norm_num)
    have h := (div_le_div_of_nonneg_right (hSX.trans hx) hD.le).trans hTiny
    nlinarith only [h,show 8*S/D=8*(S/D) by ring]
  obtain ⟨K,hK,_,hW⟩ := hW r i g hg
  obtain ⟨K',hK',hL⟩ := hL r i g hg
  have hsame : K'=K := tendsto_nhds_unique hK' hK
  subst K'
  have hD' : D=wheelCutDensity N (lowerCommonM₀ N) i := by
    unfold D
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hRows (e : CutEdge g) : ((C.offers e).card:ℝ)≤(1+ζ)*D := by
    have H := degree_gate_true_moving_live_rows N r i a g hg e
    rw [←hD',←degree_gate_physical_offers_card_exact g T hw e] at H
    change |((C.offers e).card:ℝ)-D|≤ζ*D at H
    nlinarith only [(abs_le.mp H).2]
  have hRows' (e : CutEdge g) : ((C.offers e).card:ℝ)≤2*D :=
    (hRows e).trans (mul_le_mul_of_nonneg_right (by linarith) hD.le)
  refine ⟨K,hK,limit_is_pairedOnUnit C (by positivity) hRows' K hK,hD,hS,?_⟩
  intro u hu e t Q m
  have hm := effective_proxy_private_band_closed C K e hS
    (fun s hs=>(hL s hs e).1.trans hLg)
    (fun s hs q hq=>(le_abs_self _).trans_lt (((hL s hs e).2 q hq).2.trans_lt (hJbound.trans_lt (by norm_num)))) u hu
  have hQ : 0<Q := Real.exp_pos _
  change (31/32)*Q≤ m ∧ m≤(32/31)*Q at hm
  have hq (q : CutFace T) :
      0≤effectiveProxyPrivateHistory C (extendMap K) t e q ∧
      effectiveProxyPrivateHistory C (extendMap K) t e q≤1/16 := by
    by_cases heq : q∈C.offers e
    · let F := fun s=>effectiveProxyPrivateHistory C (extendMap K) (degreeGateTime D s) e q
      have hF : Continuous F := (effective_proxy_private_history_continuous C _ (continuous_extendMap K) e q).comp
        (by unfold degreeGateTime; fun_prop)
      have hClosed : IsClosed {s | 0≤F s ∧ F s≤1/16} :=
        (isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const)
      have HH : Set.Ico 0 S⊆{s | 0≤F s ∧ F s≤1/16} := by
        intro s hs
        have h := (hL s hs e).2 q heq
        change 0≤F s ∧ F s≤1/16
        simp only [F,effectiveProxyPrivateHistory,heq,ite_true]
        change 0 ≤ degreeGateNormalHit K D e q s ∧ degreeGateNormalHit K D e q s ≤ 1/16
        exact ⟨h.1, (le_abs_self _).trans (h.2.trans hJbound)⟩
      have hFull := closure_minimal HH hClosed
      rw [closure_Ico hS.ne] at hFull
      exact hFull hu
    · simp [effectiveProxyPrivateHistory,heq]
  refine ⟨hm.1,hm.2,fun q=>?_,fun q hq=>?_,?_⟩
  · obtain ⟨h₀,h₁⟩ := hq q
    have hDen : 0<1-effectiveProxyPrivateHistory C (extendMap K) t e q := by linarith
    rw [effective_proxy_private_omitted_quotient C _ _ _ _ hDen.ne']
    refine ⟨h₀,h₁,div_pos (lt_of_lt_of_le (by positivity) hm.1) hDen,?_⟩
    have H := mul_le_mul_of_nonneg_left (show (15/16:ℝ)≤1-effectiveProxyPrivateHistory C (extendMap K) t e q by linarith) (show 0≤2*Q by positivity)
    exact (div_le_iff₀ hDen).mpr (hm.2.trans (by nlinarith only [H,hQ]))
  · have H := hW u e q ((mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq))
    change |effectiveResourceClampedWeight C K D u e q-1|≤δ at H
    exact div_nonneg (by linarith [(abs_le.mp H).1]) hD.le
  · refine (Finset.sum_le_sum (g:=fun _=> (1+δ)/D) (fun q hq=>?_)).trans ?_
    · have H := hW u e q ((mem_physicalFace g T hw q e).mpr ((mem_physicalCatalog g T hw q e).mp hq))
      change |effectiveResourceClampedWeight C K D u e q-1|≤δ at H
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp H).2]) hD.le
    rw [sum_const,nsmul_eq_mul]
    have hα : 0≤(1+δ)/D := by positivity
    refine (mul_le_mul_of_nonneg_right (hRows e) hα).trans ?_
    have H : ((1+ζ)*D)*((1+δ)/D)=(1+ζ)*(1+δ) := by field_simp [hD.ne']
    rw [H]
    have hP := mul_le_mul (show 1+ζ≤(1001/1000:ℝ) by linarith)
      (show 1+δ≤(1001/1000:ℝ) by linarith) (by positivity) (by norm_num)
    exact hP.trans (by norm_num)

#print axioms effective_proxy_actual_private_inputs
end
end JSP960.TrueFourCycle
