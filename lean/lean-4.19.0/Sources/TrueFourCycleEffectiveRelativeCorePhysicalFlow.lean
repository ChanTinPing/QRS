module

public import TrueFourCycleEffectiveRelativeCoreFlow
public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
public import TrueFourCycleEffectiveRelativeCorePhysicalFixedRow
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3500000 in
theorem effective_core_physical_relative_flow {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let R := degreeGateNormHorizon h
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let C := physicalCatalog g T hw
      ∀ (F : Finset Edge) (V : Finset ℕ) (B : Finset Offer),
        ((F.card+V.card+B.card:ℕ):ℝ)≤X →
        let D := effectiveDirectedCoreCatalogue C (fun e=>e.val∉F ∧ e.val.1∉V ∧ e.val.2∉V)
          (fun q=>q.val∉B)
        ∃ K K' : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
          Tendsto C.depthMap atTop (𝓝 K) ∧ Tendsto D.depthMap atTop (𝓝 K') ∧
          ∀ s∈Set.Ico 0 R, ∀ e,
            let t := degreeGateTime h s
            |effectiveCoreRootRatio C D (extendMap K) (extendMap K') e t|≤61480*X^3/h ∧
            ∀ q,|effectiveCoreOmittedRatio C D (extendMap K) (extendMap K') e q t-
                  effectiveCoreRootRatio C D (extendMap K) (extendMap K') e t|≤768*R/h := by
  filter_upwards [effective_core_physical_inputs ha haε hv hvε,
    effective_core_actual_old_hit_log ha haε hv hvε,
    effective_core_physical_numbers hv hvε,eventually_ge_atTop (12:ℕ)] with N hInput hLogs hNum hN
  intro r i g hg h R X T hw C F V B hLen D
  let j : ℝ := ((F.card+V.card+B.card:ℕ):ℝ)
  let ζ := nativeDegreeMovingStripe N i
  let δ := 2200*X^3*ζ
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨hh,hX,hR,hRX,hδ,hTiny,hSmall,hCap⟩ := hNum i hi
  obtain ⟨hRows,hSem,U,hU,hInputs⟩ := hInput r i g hg
  obtain ⟨L,hL,hLaws⟩ := hLogs r i g hg
  obtain ⟨K,K',hK,hK',hc,hd⟩ := effective_directed_core_exists_paired_field C
    (fun e=>e.val∉F ∧ e.val.1∉V ∧ e.val.2∉V) (fun q=>q.val∉B)
    (B:=2*h) (by positivity) hRows
  have hU₀ : U=K := tendsto_nhds_unique hU hK
  have hL₀ : L=K := tendsto_nhds_unique hL hK
  subst U L
  let J := extendMap K
  let J' := extendMap K'
  have hD' (e : CutEdge g) : (D.offers e)⊆C.offers e :=
    effective_directed_core_catalogue_subset C _ _ e
  have hDel (e : CutEdge g) : (((C.offers e)\(D.offers e)).card:ℝ)≤j := by
    unfold j
    exact_mod_cast (effective_core_physical_defect g T hw F V B e :
      ((C.offers e)\(D.offers e)).card≤F.card+V.card+B.card)
  let A := -physicalTransition g T hw h
  have hA (z : CutEdge g→ℝ) (e : CutEdge g) :
    (A z) e= -∑ q∈C.offers e,h⁻¹*(z (C.left e q)+z (C.right e q)) := by
    change -((physicalTransition g T hw h) z e)=_
    rw [effective_core_physical_transition_row]
  have hOp (s : ℝ) (hs : s∈Set.Icc 0 R) :
    ‖NormedSpace.exp (s • A)‖≤X := by
    unfold A
    rw [smul_neg,←neg_smul]
    exact hSem s hs
  obtain ⟨q₀,hq₀⟩ := degree_gate_t4_good_nonempty N hN a ha i g hg.1
  let qa : CutFace T := ⟨q₀,hq₀⟩
  refine ⟨K,K',hK,hK',?_⟩
  intro S hS e
  have hTI (s : ℝ) (hs : s∈Set.Ioo 0 S) : effectiveLinkPhysicalTime h s∈Set.Ioo 0 1 :=
    degree_gate_normal_time_interval h s hh ⟨hs.1,hs.2.trans hS.2⟩
  have hTC (s : ℝ) (hs : s∈Set.Icc 0 S) : effectiveLinkPhysicalTime h s∈Set.Ico 0 1 := by
    rcases hs.1.eq_or_lt with hzero|hpos
    · rw [←hzero]
      change degreeGateTime h 0∈Set.Ico 0 1
      rw [degree_gate_normal_time_zero]
      norm_num
    · exact Set.Ioo_subset_Ico_self (degree_gate_normal_time_interval h s hh ⟨hpos,hs.2.trans_lt hS.2⟩)
  have hOld (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) :
      let t := effectiveLinkPhysicalTime h s
      effectiveRowPresentHit C J e q t≤1/4 ∧ C.survive J e t≠0 ∧ C.omit J e q t≠0 ∧
      |C.omit J e q t|≤4*Real.exp (-s) ∧ (q∈C.offers e → |J e q t|≤8*R/h) := by
    have hqS : s∈Set.Ico 0 R := ⟨hs.1,hs.2.trans_lt hS.2⟩
    obtain ⟨hSlot,hM,hO,hC⟩ := (hInputs s hqS e).2 hCap q
    exact ⟨hSlot,hM.ne',hO.ne',hC,fun hq=>((hLaws s hqS e).2 q hq).2⟩
  have hNew (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) :
      effectiveRowPresentHit D J' e q (effectiveLinkPhysicalTime h s)<1 := by
    by_cases hq : q∈D.offers e
    · rw [effectiveRowPresentHit,ite_eq_left hq]
      have H := hTC s hs
      exact (limitHit_bounds D K' hK' ⟨_,⟨H.1,H.2.le⟩⟩ e q).2.trans_lt H.2
    · rw [effectiveRowPresentHit,ite_eq_right hq]
      norm_num
  have hW (s : ℝ) (hs : s∈Set.Icc 0 S) (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) :
      let w := effectiveCoreVectorWeight C J h S s e q
      0≤w ∧ w≤2/h ∧ |w-h⁻¹|≤δ/h := by
    have hqS : s∈Set.Ico 0 R := ⟨hs.1,hs.2.trans_lt hS.2⟩
    have H := (hInputs s hqS e).1 q hq
    simp only [effectiveCoreVectorWeight,effectiveCoreClampedTime,effective_core_window_clamp_eq hs]
    refine ⟨?_,(le_abs_self _).trans H.1,H.2⟩
    have hM := ((hInputs s hqS e).2 hCap q).2.1
    have hO (f : CutEdge g) := ((hInputs s hqS f).2 hCap q).2.2.1
    unfold effectiveCoreTriangleWeight privateOmittedTriple
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) hh.le)
      (div_nonneg (mul_nonneg (hO e).le (mul_nonneg (hO _).le (hO _).le)) hM.le)
  exact effective_core_directed_flow C D J J' (continuous_extendMap K) (continuous_extendMap K') hc hd A
    hh hS.1 hS.2.le hRX hX (show 0≤j by positivity) hLen hδ hTiny hSmall hOp
    hD' (fun _ _ _=>rfl) (fun _ _ _=>rfl) hRows hDel hA hTI
    (fun s hs=>Set.Ico_subset_Icc_self (hTC s hs)) hOld (fun s hs f=>(hOld s hs f qa).2.1)
    hNew hW S ⟨hS.1,le_rfl⟩ e

#print axioms effective_core_physical_relative_flow
end
end JSP960.TrueFourCycle
