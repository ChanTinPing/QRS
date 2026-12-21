module

-- Source only. Static fixed-start open positive bills on the actual common field.
public import TrueFourCycleAdjacentOpenShortPositiveWordBill
public import TrueFourCycleAdjacentOpenShortStaticPhysical
public import TrueFourCycleEffectiveSignedResourceProxyPathRetainedNearUnit
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

theorem adjacent_open_static_weight_envelope
    {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}
    (A : Matrix I I ℝ) (z : I) (w : Fin L→I) {D B f : ℝ}
    (_hD : 0<D) (hA : ∀ x y,A x y=0∨A x y=D⁻¹) (_hB : 0≤B)
    (hF : f≤B*(D⁻¹)^L)
    (hZero : (∃ j : Fin L,A ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j.castSucc) ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j.succ)=0) → f≤0) :
    f≤B*(∏ j : Fin L,effectiveWalkStep (fun _=>A) z w j 0) := by
  let X := Fin.cons (α:=fun _ : Fin (L+1)=>I) z w
  by_cases h : ∃ j : Fin L,A (X j.castSucc) (X j.succ)=0
  · obtain ⟨k,hk⟩ := h
    have hk' : effectiveWalkStep (fun _=>A) z w k 0=0 := hk
    have hProd : (∏ j : Fin L,effectiveWalkStep (fun _=>A) z w j 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk'
    rw [hProd,mul_zero]
    exact hZero ⟨k,hk⟩
  · have hr (j : Fin L) : effectiveWalkStep (fun _=>A) z w j 0=D⁻¹ := by
      change A (X j.castSucc) (X j.succ)=D⁻¹
      exact (hA _ _).resolve_left (fun e=>h ⟨j,e⟩)
    simp only [hr,prod_const,card_univ,Fintype.card_fin]
    exact hF

set_option maxHeartbeats 9000000 in
/-- The fixed-start positive full word sum, bad-word union and
independent-product overlap on the literal K. No extra endpoint
census and no signed expansion appear in any of these three bills. -/
theorem eventually_adjacent_open_short_same_field_static_bills {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      (∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤20) →
      let D := lowerCommonD n
      let U := degreeGateNormHorizon D
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        ∀ (law : CutEdge g→Measure ℝ), (∀ e,IsProbabilityMeasure (law e)) →
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
        ∀ (u : GraphVertex g) (z : effectivePhysicalSpoke g u) (L : ℕ),
        0<L → (L:ℝ)≤(1+Real.log (n:ℝ))^2 →
        let I := effectivePhysicalSpoke g u
        let ν (w : Fin L→I) := effectiveLabelPathLifetimes (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w)
          (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
        let Y (w : Fin L→I) := adjacentOpenPositiveProbeMass (ν w) 1 1
        let C := (((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*U)+4*D⁻¹)
        let P (w : Fin L→I) := ¬Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w)
        let Q (w : Fin L→I) := Function.Injective (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) ∧ ∃ i j : Fin (L+1),
          i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧
          edge (offEndpoint u.val ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) i).val.val)
            (offEndpoint u.val ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j).val.val)∈g
        let Z (w : Fin L→I) := effectiveProxySignedIndepOverlap (fun _=>clockMeasure) (ν w) 1 1
        (∑ w,Y w)≤2*C ∧
        (∑ w,if P w then Y w else 0)+(∑ w,if Q w then Y w else 0)≤
          C*(42*((L+1:ℕ):ℝ)^2)/D ∧
        (∑ w,|Z w|)≤8/D := by
  filter_upwards [eventually_adjacent_open_static_physical_debts native_c4_cut_a_pos,
    effective_proxy_actual_retained_near_unit ha haε hv hvε (c:=1) zero_le_one,
    eventually_ge_atTop (12:ℕ)] with n hStatic hKappa hn
  intro r g hg hNative hTriple D U os Γ K hK law hProb hLaw u z L hL hSize I ν Y C P Q Z
  letI : ∀ e,IsProbabilityMeasure (law e) := hProb
  have hD₁ : 1≤D := (native_moving_stripe_pointwise n hn (lowerCommonSteps n) le_rfl).1
  have hD₀ : 0<D := zero_lt_one.trans_le hD₁
  have hU : 0≤U := (degree_gate_normal_horizon_pos D hD₀).le
  have hTime : effectiveLinkPhysicalTime D U=1 := degree_gate_normal_time_final D hD₀
  have ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1 := by rw [hTime]; norm_num
  obtain ⟨κ,hκ,hUpper,hGrowth⟩ := hKappa r g hg K hK
  have hκL := hGrowth L (by simpa only [one_mul] using hSize)
  have hQ (e : CutEdge g) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t := by
    rw [hLaw e t ht]
    exact hUpper e t ht
  let A := effectivePhysicalLink g u D
  let F (w : Fin L→I) := ∏ j : Fin L,effectiveWalkStep (fun _=>A) z w j 0
  have hA (i j : I) : A i j=0∨A i j=D⁻¹ := by
    unfold A effectivePhysicalLink
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hC : 0≤C := by unfold C; positivity
  have hCase (w : Fin L→I) : Y w≤C*(D⁻¹)^L ∧
      ((∃ j : Fin L,A ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j.castSucc) ((Fin.cons (α:=fun _ : Fin (L+1)=>I) z w) j.succ)=0)→Y w=0) := by
    have H := adjacent_open_common_short_physical_positive u hD₁ hU hκ L hL hκL ht law hQ (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w)
    dsimp only at H
    rwa [hTime] at H
  have hY (w : Fin L→I) : Y w≤C*F w := adjacent_open_static_weight_envelope A z w hD₀ hA hC
    (hCase w).1 (fun h=>((hCase w).2 h).le)
  have hB (w : Fin L→I) : |Z w|≤(4*D⁻¹)*F w := by
    let μ := fun _ : Fin L=>clockMeasure
    letI : ∀ a,IsProbabilityMeasure (ν w a) := by intro a; cases a <;> infer_instance
    have hJ := effective_proxy_indep_overlap_abs μ (ν w) 1 1
    have hν := effective_proxy_full_rim_path_calibrated u hD₀ hκ law hQ (Fin.cons (α:=fun _ : Fin (L+1)=>I) z w)
    have hi := effective_proxy_independent_uniform_word (ν w) hD₁ hU hU hκ hκL ht ht hν
    rw [hTime,pow_succ] at hi
    have hZi : |Z w|≤(4*D⁻¹)*(D⁻¹)^L := (hJ.trans hi).trans_eq (by ring)
    refine adjacent_open_static_weight_envelope A z w hD₀ hA (by positivity) hZi ?_
    intro hh
    have hE := adjacent_open_positive_probe_bill_exact (ν w) 1 1
    dsimp only at hE
    have hMain : 0≤effectiveProxyPositiveMainBill μ (ν w) 1 1 := by
      exact add_nonneg (sum_nonneg fun _ _=>ENNReal.toReal_nonneg) (sum_nonneg fun _ _=>ENNReal.toReal_nonneg)
    have hz : Y w=0 := (hCase w).2 hh
    change Y w=effectiveProxyPositiveMainBill μ (ν w) 1 1+_ at hE
    exact hJ.trans (by linarith only [hE,hz,hMain])
  obtain ⟨hFull,hBad⟩ := hStatic g (physicalCompleteOffers n) hNative hD₀ hTriple L hSize u z
  constructor
  · rw [mul_comm 2]
    exact (sum_le_sum (fun w _=>hY w)).trans
      (by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hFull hC)
  constructor
  · have hI (R : (Fin L→I)→Prop) [DecidablePred R] :
        (∑ w,if R w then Y w else 0)≤C*(∑ w,if R w then F w else 0) := by
      rw [mul_sum]
      exact sum_le_sum fun w _=>by by_cases h : R w <;> simp [h,hY w]
    refine (add_le_add (hI P) (hI Q)).trans ?_
    rw [←mul_add]
    exact (mul_le_mul_of_nonneg_left hBad hC).trans_eq (by ring)
  · refine (sum_le_sum fun w _=>hB w).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hFull (by positivity)).trans_eq ?_
    ring

#print axioms eventually_adjacent_open_short_same_field_static_bills
end
end JSP960.TrueFourCycle
