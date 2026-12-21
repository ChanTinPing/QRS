module

public import TrueFourCycleLongInjectiveActualDebitCommonDepth
public import TrueFourCycleSameMOrdinaryFromJointThin
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- A sector of the literal one-orientation marked derivative.
It retains the original occupied roots, live offers, gradient,
marked coefficient, dial weight, and the single factor two. -/
def offThinNativeSignedSector {I : Type*} [Fintype I] (N d : ℕ) (G : Graph)
    (base : Offer) (tag : DegreeGateHostMarkedObject→I) (j : I) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  (∑ e∈G.toFinset,offShortReleaseActualGradient N base G e*
    (∑ τ∈T,∫ b in (0:ℝ)..1,(1-b)*(2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter
        (fun z=>tag z=j),degreeGateNativeMarkedCoefficient N d G 1 b z)))/(T.card:ℝ)

theorem off_thin_native_sector_partition {I : Type*} [Fintype I] (N d : ℕ)
    (G : Graph) (base : Offer) (tag : DegreeGateHostMarkedObject→I) :
    longInjectiveFiniteOrdinaryMean N d G (offShortReleaseActualGradient N base G)=
      ∑ j : I,offThinNativeSignedSector N d G base tag j := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C (e : Edge) (τ : Offer) (j : I) (b : ℝ) :=
    (1-b)*(2*∑ z∈(longInjectiveOriginalRootMarkBank N d G e τ).filter
      (fun z=>tag z=j),degreeGateNativeMarkedCoefficient N d G 1 b z)
  have hPart (e : Edge) (τ : Offer) (b : ℝ) :
      (1-b)*degreeGateDirectCurv T d e none 1 τ b =
        ∑ j : I,C e τ j b := by
    let A := longInjectiveOriginalRootMarkBank N d G e τ
    let f := degreeGateNativeMarkedCoefficient N d G 1 b
    have hSum : (∑ j : I,∑ z∈A.filter (fun z=>tag z=j),f z)=∑ z∈A,f z := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _=>?_)
      simp [eq_comm]
    rw [longInjective_original_root_full_curv N d G e τ 1 b]
    change (1-b)*(2*∑ z∈A,f z)=∑ j : I,(1-b)*(2*∑ z∈A.filter (fun z=>tag z=j),f z)
    simp only [←Finset.mul_sum,hSum]
  have hCont (e : Edge) (τ : Offer) (j : I) : Continuous (C e τ j) :=
    (continuous_const.sub continuous_id).mul (continuous_const.mul
      (continuous_finset_sum _ (fun z _=>longInjective_native_mark_dial_continuous N d G 1 z)))
  have hI (e : Edge) (τ : Offer) :
      (∫ b in (0:ℝ)..1,(1-b)*degreeGateDirectCurv T d e none 1 τ b)=
      ∑ j : I,∫ b in (0:ℝ)..1,C e τ j b := by
    rw [←intervalIntegral.integral_finset_sum]
    · exact intervalIntegral.integral_congr (fun b _=>hPart e τ b)
    · intro j _
      exact (hCont e τ j).intervalIntegrable _ _
  let E := G.toFinset
  let F (e : Edge) (τ : Offer) (j : I) :=
    offShortReleaseActualGradient N base G e*(∫ b in (0:ℝ)..1,C e τ j b)/(T.card:ℝ)
  have hFin :
      (∑ e∈E,∑ τ∈T,∑ j : I,F e τ j)=(∑ j : I,∑ e∈E,∑ τ∈T,F e τ j) := by
    calc
      _ = ∑ e∈E,∑ j : I,∑ τ∈T,F e τ j := by
        exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
      _ = _ := Finset.sum_comm
  unfold longInjectiveFiniteOrdinaryMean offThinNativeSignedSector
  simpa only [F,E,C,hI,Finset.sum_div,Finset.mul_sum,T] using hFin

/-- Deterministic vanishing depth error and the costs at their
original signed host. No independent history is introduced. -/
def offThinApproxError (N : ℕ) : ℝ := ((N:ℝ)+1)^(-3:ℝ)

def offThinSectorCharge {I : Type*} [Fintype I]
    (d : ℕ→ℕ→ℕ) (base : Offer)
    (tag : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→I)
    (N i : ℕ) (G : Graph) : ℝ :=
  offThinApproxError N+
    ∑ j : I,max 0 (-offThinNativeSignedSector N (d N i) G base (tag N i G) j)

theorem off_thin_sector_charge_nonneg {I : Type*} [Fintype I]
    (d : ℕ→ℕ→ℕ) (base : Offer)
    (tag : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→I) (N i : ℕ) (G : Graph) :
    0≤offThinSectorCharge d base tag N i G := by
  unfold offThinSectorCharge
  exact add_nonneg (by unfold offThinApproxError; positivity)
    (Finset.sum_nonneg (fun _ _=>le_max_left _ _))

/-- Depth thresholds are selected before the accepted host. The
exact full drift differs from the finite signed ring by a single
vanishing error, even if individual sectors have no stable limit. -/
theorem off_thin_choose_actual_common_depth (base : Offer)
    (D₀ : ℕ→ℕ→ℕ) :
    ∃ D : ℕ→ℕ→ℕ,(∀ N i,D₀ N i≤D N i) ∧
      ∀ N i (G : Graph),G.Sublist (physicalCompleteGraph N) →
        (liveProposals (physicalCompleteOffers N) G).Nonempty →
        |longInjectiveFiniteOrdinaryMean N (D N i) G (offShortReleaseActualGradient N base G)-
          ordinaryNativeSignedLinearDrift N base (ordinaryNominalCenter N) i G|≤offThinApproxError N := by
  have hReady (N : ℕ) := longInjective_actual_debit_common_depth N base (offThinApproxError N)
    (by unfold offThinApproxError; positivity)
  let D (N i : ℕ) := max (D₀ N i) (hReady N).choose
  refine ⟨D,fun N i=>le_max_left _ _,?_⟩
  intro N i G hG hLive
  exact (hReady N).choose_spec G hG hLive (D N i) (le_max_right _ _)

theorem off_thin_actual_host_debit_of_sector_charge {I : Type*} [Fintype I]
    (d : ℕ→ℕ→ℕ) (base : Offer)
    (tag : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→I)
    (N i : ℕ) (G : Graph)
    (hApprox :
      |longInjectiveFiniteOrdinaryMean N (d N i) G (offShortReleaseActualGradient N base G)-
        ordinaryNativeSignedLinearDrift N base (ordinaryNominalCenter N) i G|≤offThinApproxError N) :
    ordinaryNativeNegativeDebit N base (ordinaryNominalCenter N) i G ≤
      offThinSectorCharge d base tag N i G := by
  rw [ordinary_native_negative_debit_eq]
  exact off_thin_negative_debit_host_fold Finset.univ _ _ _
    (offThinNativeSignedSector N (d N i) G base (tag N i G)) _ (by unfold offThinApproxError; positivity)
    hApprox (off_thin_native_sector_partition N (d N i) G base (tag N i G))
    (fun _ _=>le_rfl)


/-- Import finite, original-node prices into the exact historical
pump, with one pre-rank depth and one finite grouping. It suffices
to prove each signed sector's hostwise negative part has the
summable guarded mean below. -/
theorem ordinary_joint_thin_budget_of_actual_sector_bills {I : Type*} [Fintype I]
    (r : ℕ) (base : Offer) (D₀ : ℕ→ℕ→ℕ)
    (tag : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→I) (B : ℕ→ℕ→I→ℝ)
    (hPrice : ∀ᶠ N : ℕ in atTop, ∀ i∈ordinaryThinBand N,∀ d≥D₀ N i,∀ j : I,
      ordinaryJointThinChargeMean r N i (fun G=>
        max 0 (-offThinNativeSignedSector N d G base (tag N i G) j))≤B N i j)
    (hSum : Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,∑ j : I,B N i j)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0)) :
    ∃ C : ℕ→ℕ→Graph→ℝ,OrdinaryJointThinBudget r base C := by
  obtain ⟨D,hD,hApprox⟩ := off_thin_choose_actual_common_depth base D₀
  let C := offThinSectorCharge D base tag
  have hPos : ∀ N i G,0≤C N i G := off_thin_sector_charge_nonneg D base tag
  have hApproxPos (N : ℕ) : 0≤offThinApproxError N := by unfold offThinApproxError; positivity
  refine ⟨C,⟨hPos,?_,?_⟩⟩
  · filter_upwards [off_short_release_deep_guard_live_lower,off_short_release_actual_harmonic_grid,
      eventually_ge_atTop (12:ℕ)] with N hLive hGrid hN
    intro i hi G hg
    have hi' : i<lowerCommonSteps N := (mem_Ico.mp hi).2
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'.le
    have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    have hiCut : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := by
      rw [show offDeepEta = sharedCutEta by norm_num [offDeepEta,sharedCutEta] ]
      exact hi'.le
    have hCorridor := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hiCut
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
      (Real.rpow_pos_of_pos hN0 _).trans_le hCorridor.2.2.1
    have hLiveFloor : 0<offShortReleaseLiveFloor N i := by
      unfold offShortReleaseLiveFloor wheelCutMass
      exact div_pos (mul_pos hm hh) (by norm_num)
    have hOffers := hLiveFloor.trans_le (hLive i G hg.1.1)
    have hNonempty : (liveProposals (physicalCompleteOffers N) G).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hOffers)
    exact off_thin_actual_host_debit_of_sector_charge D base tag N i G
      (hApprox N i G hg.1.2.2 hNonempty)
  · have hInv := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    have hLim := hSum.add hInv
    simp only [add_zero] at hLim
    refine squeeze_zero' (Eventually.of_forall (fun N=>?_)) ?_ hLim
    · apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      apply Finset.sum_nonneg
      intro i _
      have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N)
        (offLongRootJointGuard r N) (fun _=>0) (C N i) i 0 (physicalCompleteGraph N)
        (fun G _=>hPos N i G)
      change 0≤guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
        (C N i) i 0 (physicalCompleteGraph N)
      rwa [ordinary_guarded_zero_score] at H
    · filter_upwards [hPrice,eventually_ge_atTop (12:ℕ)] with N hPrices hN
      let M := ordinaryThinBand N
      let ε := offThinApproxError N
      have hMean (i : ℕ) (hi : i∈M) :
          ordinaryJointThinChargeMean r N i (C N i)≤ε+∑ j : I,B N i j := by
        change guardedHostMean (physicalCompleteOffers N) (offLongRootJointGuard r N)
          (fun G=>ε+∑ j : I,max 0 (-offThinNativeSignedSector N (D N i) G base (tag N i G) j))
          i 0 (physicalCompleteGraph N)≤_
        rw [degree_gate_guarded_mean_add,offShortGuardedFiniteSum Finset.univ N i (offLongRootJointGuard r N)]
        exact add_le_add (degree_gate_guarded_mean_const_le _ _ _ (hApproxPos N) _ _ _)
          (Finset.sum_le_sum (fun j _=>hPrices i hi (D N i) (hD N i) j))
      have hCardNat : M.card≤lowerCommonSteps N := by
        unfold M ordinaryThinBand
        rw [Nat.card_Ico]
        exact Nat.sub_le _ _
      have hCard : (M.card:ℝ)≤(N:ℝ)^2 :=
        (show (M.card:ℝ)≤(lowerCommonSteps N:ℝ) by exact_mod_cast hCardNat).trans
          (ordinary_finite_band_card_upper N hN)
      have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
      have hN0 : 0<(N:ℝ) := zero_lt_one.trans_le hN1
      have hDen : 1≤(N:ℝ)^(3/2:ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have hErr : (M.card:ℝ)*ε≤(N:ℝ)^(-1:ℝ) := by
        have hE : ε≤(N:ℝ)^(-3:ℝ) := by
          unfold ε offThinApproxError
          exact Real.rpow_le_rpow_of_nonpos hN0 (by linarith) (by norm_num)
        calc
          _ ≤ (N:ℝ)^2*(N:ℝ)^(-3:ℝ) := mul_le_mul hCard hE (hApproxPos N) (by positivity)
          _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_add hN0]; norm_num
      have H := sum_le_sum hMean
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at H
      refine (div_le_div_of_nonneg_right H (zero_le_one.trans hDen)).trans ?_
      rw [add_div,add_comm]
      exact add_le_add_left ((div_le_self (mul_nonneg (Nat.cast_nonneg M.card) (hApproxPos N)) hDen).trans hErr) _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
