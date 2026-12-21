module

public import TrueFourCycleSameMOrdinaryQuarterInitializerOriented
@[expose] public section

/-! Source only. The exact native endpoint at the common accepted cut, conditional on a thin signed compensator estimate. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.JointRankLaw (acceptedTrace)
open JSP960.BookSingleSurvival.RankPermutation (rankList)
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_const_rpow_oriented_window_tail (K : ℝ) {e w : ℝ} (h : e<w) :
    Tendsto (fun n : ℕ=>K*((n:ℝ)^e)/(n:ℝ)^w) atTop (𝓝 0) := by
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hcast).const_mul K
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  change K*(n:ℝ)^(-(w-e))=K*(n:ℝ)^e/(n:ℝ)^w
  rw [show -(w-e)=e-w by ring,Real.rpow_sub hn']
  ring

set_option maxHeartbeats 900000 in
theorem ordinary_actual_nominal_private_oriented_guarded_tail_at_cut {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (r : ℕ) (base : Offer) (K : ℕ→ℕ)
    (hK : ∀ᶠ n : ℕ in atTop,actualCut (1/4:ℝ) n≤K n ∧ K n≤lowerCommonSteps n)
    (hDebit : Tendsto (fun n : ℕ=>ordinaryNativeAbsoluteWindowCompensator n r
      (actualCut (1/4:ℝ) n) (K n) a base (ordinaryNominalCenter n)/
        (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) (s : ℝ) (hs : |s|=1)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativeSignedPrefixPrivateBad n r (K n) a base
        (ordinaryNominalCenter n) s (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  classical
  let c : ℝ := ε/4
  let D (n : ℕ) :=
    ordinaryNativeAbsoluteWindowCompensator n r (actualCut (1/4:ℝ) n) (K n) a base (ordinaryNominalCenter n)
  let B₁ (n : ℕ) := 3*(n:ℝ)^(-1:ℝ)/(n:ℝ)^(0:ℝ)
  let B₂ (n : ℕ) := ((4*262144^2:ℝ)/c^2)*(n:ℝ)^(9/4:ℝ)/(n:ℝ)^(3:ℝ)
  let B₃ (n : ℕ) := (4294967296/c)*(n:ℝ)^(7/5:ℝ)/(n:ℝ)^(3/2:ℝ)
  let B₄ (n : ℕ) := (4194304/c^2)*(n:ℝ)^(5/2-sharedCutEta+128*v)/(n:ℝ)^(3:ℝ)
  let B₅ (n : ℕ) := (1/c)*(D n/(n:ℝ)^(3/2:ℝ))
  let B₆ (n : ℕ) := (384/c)*(n:ℝ)^(3/2-sharedCutEta+64*v)/(n:ℝ)^(3/2:ℝ)
  have hTop : 64*(canonicalBFLGamma/10000)<sharedCutEta := by
    norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hEta : 64*v<sharedCutEta :=
    (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤64)).trans_lt hTop
  have h₁ : Tendsto B₁ atTop (𝓝 0) := ordinary_const_rpow_oriented_window_tail 3 (by norm_num)
  have h₂ : Tendsto B₂ atTop (𝓝 0) := ordinary_const_rpow_oriented_window_tail _ (by norm_num)
  have h₃ : Tendsto B₃ atTop (𝓝 0) := ordinary_const_rpow_oriented_window_tail _ (by norm_num)
  have hEtaHalf : sharedCutEta<1/2 := by norm_num [sharedCutEta]
  have h₄ : Tendsto B₄ atTop (𝓝 0) :=
    ordinary_const_rpow_oriented_window_tail _ (by linarith only [hEta,hEtaHalf])
  have h₅ : Tendsto B₅ atTop (𝓝 0) := by
    have H : Tendsto (fun n=>D n/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := hDebit
    simpa only [mul_zero] using H.const_mul (1/c)
  have h₆ : Tendsto B₆ atTop (𝓝 0) := ordinary_const_rpow_oriented_window_tail _ (by linarith only [hEta])
  have hLim := ((h₁.add h₂).add h₃).add ((h₄.add h₅).add h₆)
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [eventually_ordinary_quarter_private_initial_oriented_tail ha ha' hv hv'
        (ε/2) (by positivity) s hs,
      eventually_ordinary_actual_window_signed_of_absolute_compensator ha ha' hv hv',
      hK,eventually_ge_atTop (1:ℕ)] with n hInit hWindow hK hn
    let N := (n:ℝ)
    let A := actualCut (1/4:ℝ) n
    let u : ℝ := c*N^(3/2:ℝ)
    have hN : 0<N := by unfold N; exact_mod_cast (show 0<n by omega)
    have hp : 0<N^(3/2:ℝ) := Real.rpow_pos_of_pos hN _
    have hc : 0<c := by unfold c; positivity
    have hu : 0<u := mul_pos hc hp
    obtain ⟨hq,hqCap⟩ := ordinary_nominal_center_window_caps hn
    have hStep := hWindow r A (K n) hK.1 hK.2 base (ordinaryNominalCenter n) hq hqCap s ((ε/2)*N^(3/2:ℝ)) u hs hu
    have hLen : (ε/2)*N^(3/2:ℝ)+2*u = ε*N^(3/2:ℝ) := by unfold u c; ring
    rw [hLen] at hStep
    have hInitial := hInit r base
    dsimp only at hInitial
    have hSq : u^2=c^2*N^(3:ℝ) := by
      unfold u
      rw [mul_pow,←Real.rpow_mul_natCast hN.le]
      norm_num
    have hHalf : (ε/2/4)*N^(3/2:ℝ)=u/2 := by unfold u c; ring
    have hInitBound := hStep.trans (add_le_add_right hInitial _)
    change _ ≤ ((B₁ n+B₂ n)+B₃ n)+((B₄ n+B₅ n)+B₆ n)
    apply hInitBound.trans
    change
      (3*N^(-1:ℝ)+(262144^2:ℝ)*N^(9/4:ℝ)/((ε/2/4)*N^(3/2:ℝ))^2+
        2147483648*N^(7/5:ℝ)/((ε/2/4)*N^(3/2:ℝ)))+
        (4194304*N^(5/2-sharedCutEta+128*v)/u^2+
          (D n+384*N^(3/2-sharedCutEta+64*v))/u) ≤ _
    rw [hHalf,div_pow,hSq]
    unfold B₁ B₂ B₃ B₄ B₅ B₆
    simp only [Real.rpow_zero,div_one]
    apply le_of_eq
    have hp3 : 0<N^(3:ℝ) := Real.rpow_pos_of_pos hN _
    change _=((3*N^(-1:ℝ)+((4*262144^2:ℝ)/c^2)*N^(9/4:ℝ)/N^(3:ℝ))+
      (4294967296/c)*N^(7/5:ℝ)/N^(3/2:ℝ))+
      (((4194304/c^2)*N^(5/2-sharedCutEta+128*v)/N^(3:ℝ)+
        (1/c)*(D n/N^(3/2:ℝ)))+(384/c)*N^(3/2-sharedCutEta+64*v)/N^(3/2:ℝ))
    unfold u
    field_simp [hc.ne',hp.ne',hp3.ne']; ring

theorem ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_compensator
    {a v : ℝ} (ha : 0<a) (ha' : a/4≤2*sharedCutEta)
    (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer)
    (hThin : Tendsto (fun n : ℕ=>ordinaryNativeAbsoluteWindowCompensator n r
      (ordinaryQuarterJoin n) (lowerCommonSteps n) a base (ordinaryNominalCenter n)/
        (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  have hSum := (ordinary_thick_absolute_window_compensator_tendsto ha ha' hv hv' r base).add hThin
  simp only [add_zero] at hSum
  have hDebit : Tendsto (fun n : ℕ=>ordinaryNativeAbsoluteWindowCompensator n r
      (actualCut (1/4:ℝ) n) (lowerCommonSteps n) a base (ordinaryNominalCenter n)/
        (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    apply hSum.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    obtain ⟨hAJ,hJH⟩ := ordinary_actual_quarter_join_order n hn
    unfold ordinaryNativeAbsoluteWindowCompensator
    rw [←add_div,sum_Ico_consecutive _ hAJ hJH]
  have hCut : ∀ᶠ n : ℕ in atTop,actualCut (1/4:ℝ) n≤lowerCommonSteps n ∧
      lowerCommonSteps n≤lowerCommonSteps n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact ⟨ordinary_quarter_cut_le_shared n hn,le_rfl⟩
  have hPlus := ordinary_actual_nominal_private_oriented_guarded_tail_at_cut
    ha ha' hv hv' r base lowerCommonSteps hCut hDebit 1 (by norm_num) ε hε
  have hMinus := ordinary_actual_nominal_private_oriented_guarded_tail_at_cut
    ha ha' hv hv' r base lowerCommonSteps hCut hDebit (-1) (by norm_num) ε hε
  have hLaw := hPlus.add hMinus
  simp only [add_zero] at hLaw
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) (Eventually.of_forall (fun n=>?_)) hLaw
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · apply ordinary_finite_prob_union_of_imp
    intro z hz
    let G := physicalCompleteGraph n
    let w := acceptedTrace (lowerCommonSteps n) (scan G (rankList z)).2
    let x := ordinaryPrivateC4 n base (ordinaryNominalCenter n) (host G w)
    let t := ε*(n:ℝ)^(3/2:ℝ)
    have h : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ t< |x| :=
      of_decide_eq_true hz
    by_cases hx : 0≤x
    · have h' : (-1:ℝ)*x< -t := by
        rw [abs_of_nonneg hx] at h
        linarith only [h.2]
      exact Or.inr (decide_eq_true ⟨h.1,h'⟩)
    · have h' : (1:ℝ)*x< -t := by
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        linarith only [h.2]
      exact Or.inl (decide_eq_true ⟨h.1,h'⟩)

#print axioms ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_compensator

#print axioms ordinary_actual_nominal_private_oriented_guarded_tail_at_cut
end
end JSP960.TrueFourCycle
