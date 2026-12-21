module

-- Unverified source: the strict raw transfer expressed in (18)'s actual source units.
public import TrueFourCycleRawProxyTriangleFubini
public import TrueFourCycleNativeRawTripleHorizon
public import TrueFourCycleNativeSourcePhysicalAllRoles
public import TrueFourCycleNativeSourcePhysicalBudget
@[expose] public section

/-! The signed equal error, the changing-limit signed mixed error, and
its absolute majorant all come from the same full disabled-world three
reads and same effective two-half-brace roster. Time-zero neutral roles
use the same deterministic swaps as the fixed-time source transfer. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture MeasureTheory Set Filter
open scoped Topology BigOperators Interval
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_mixed_error_diagonal (n : ℕ) (T : Offer) (ρ : Equiv.Perm (Fin 3)) (t : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeSourceMixedError n T ρ t t h=nativeSourceOrderedEqualError n T ρ t h := by
  have hEq : nativeGateCutoffs t t=fun _=>t := by
    funext j
    fin_cases j <;> rfl
  unfold nativeSourceMixedError nativeSourceOrderedEqualError
  rw [hEq]

theorem eventually_native_raw_error_continuous_on_square :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (ρ : Equiv.Perm (Fin 3))
      (h : PrefixTrace (lowerCommonSteps n)),
        ContinuousOn (fun z : ℝ×ℝ=>nativeSourceMixedError n T ρ z.1 z.2 h)
          ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)) := by
  filter_upwards [eventually_native_effective_connected_continuousAt_below_two] with n hN
  intro T ρ h
  let r := nativeGateRootOrder T ρ
  have hr := native_gate_root_order_injective T ρ
  have hTime : Continuous (fun z : ℝ×ℝ=>nativeGateCutoffs z.1 z.2) := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_snd
  intro z hz
  have hz' (i : Fin 3) : nativeGateCutoffs z.1 z.2 i<2 := by
    fin_cases i
    · exact hz.1.2.trans_lt (by norm_num)
    · exact hz.2.2.trans_lt (by norm_num)
    · exact hz.2.2.trans_lt (by norm_num)
  have hT : ContinuousAt (fun w : ℝ×ℝ=>nativeGateCutoffs w.1 w.2) z := hTime.continuousAt
  have hA : ContinuousAt
      (fun w : ℝ×ℝ=>nativeDisabledConnectedAtPrefix n T r (nativeGateCutoffs w.1 w.2) h) z :=
    ContinuousAt.comp' (f:=fun w : ℝ×ℝ=>nativeGateCutoffs w.1 w.2) (x:=z)
      (native_disabled_connected_all_horizons_continuous n T r h).continuousAt hT
  have hB : ContinuousAt
      (fun w : ℝ×ℝ=>nativeEffectiveConnectedAtPrefix n T r hr (nativeGateCutoffs w.1 w.2) h) z :=
    ContinuousAt.comp' (f:=fun w : ℝ×ℝ=>nativeGateCutoffs w.1 w.2) (x:=z)
      (hN T r hr h (nativeGateCutoffs z.1 z.2) hz') hT
  exact (hA.sub hB).continuousWithinAt

def nativeRawHistoryMixed (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ→ℝ :=
  rawProxyMovingIntegral (fun z=>|nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h|)

def nativeRawHistoryEqual (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (t : ℝ) : ℝ :=
  |nativeSourceOrderedEqualError n T (nativePhysicalRoleSwap i) (rawProxyUnitClip t) h|

theorem eventually_native_raw_histories_continuous :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n)),
      Continuous (nativeRawHistoryMixed n T i h) ∧ Continuous (nativeRawHistoryEqual n T i h) := by
  filter_upwards [eventually_native_raw_error_continuous_on_square] with n hN
  intro T i h
  have hC := (hN T (nativePhysicalRoleSwap i) h).abs
  refine ⟨raw_proxy_moving_integral_continuous _ hC,?_⟩
  have hD := raw_proxy_unit_clip_continuous.prodMk raw_proxy_unit_clip_continuous
  have hCont := hC.comp_continuous hD
    (fun t=>⟨raw_proxy_unit_clip_mem t,raw_proxy_unit_clip_mem t⟩)
  have hEq :
      ((fun x : ℝ×ℝ=>|nativeSourceMixedError n T (nativePhysicalRoleSwap i) x.1 x.2 h|) ∘
        (fun t : ℝ=>(rawProxyUnitClip t,rawProxyUnitClip t))) = nativeRawHistoryEqual n T i h := by
    funext t
    exact congrArg abs (native_mixed_error_diagonal n T (nativePhysicalRoleSwap i) (rawProxyUnitClip t) h)
  rw [←hEq]
  exact hCont

theorem eventually_native_raw_histories_annealed :
    ∀ᶠ n : ℕ in atTop,
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      (∑ T∈physicalCompleteOffers n,∑ i : Fin 3,∑ h∈Q.outcomes,Q.weight h*
        (∫ t in (0:ℝ)..1,nativeRawHistoryEqual n T i h t))≤1473*(n:ℝ)^(3/4:ℝ)
      ∧
      (∑ T∈physicalCompleteOffers n,∑ i : Fin 3,∑ h∈Q.outcomes,Q.weight h*
        (∫ t in (0:ℝ)..1,nativeRawHistoryMixed n T i h t))≤1473*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_raw_sources_unweighted 4, eventually_native_raw_error_continuous_on_square,
    eventually_native_raw_physical_budget_cut] with n hU hC hNum
  intro Q
  have hE (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n)) :
      (∫ t in (0:ℝ)..1,nativeRawHistoryEqual n T i h t) =
        ∫ t,|nativeSourceOrderedEqualError n T (nativePhysicalRoleSwap i) t h| ∂clockMeasure := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    change (∫ t in Ioc (0:ℝ) 1,nativeRawHistoryEqual n T i h t) =
      ∫ t in Ioc (0:ℝ) 1,|nativeSourceOrderedEqualError n T (nativePhysicalRoleSwap i) t h|
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    unfold nativeRawHistoryEqual
    rw [raw_proxy_unit_clip_eq ⟨ht.1.le,ht.2⟩]
  have hM (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n)) :
      (∫ t in (0:ℝ)..1,nativeRawHistoryMixed n T i h t) =
      ∫ z in nativeSourceTimeTriangle,|nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h|
        ∂clockMeasure.prod clockMeasure :=
    (raw_proxy_triangle_fubini _ (hC T (nativePhysicalRoleSwap i) h).abs).symm
  constructor
  · simp_rw [hE]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,491*(n:ℝ)^(3/4:ℝ) := Finset.sum_le_sum (fun i _=>
        (hU (fun _=>nativePhysicalRoleSwap i)).1.trans hNum.1)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  · simp_rw [hM]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,491*(n:ℝ)^(3/4:ℝ) := Finset.sum_le_sum (fun i _=>
        (hU (fun _=>nativePhysicalRoleSwap i)).2.trans hNum.1)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

#print axioms eventually_native_raw_histories_annealed
end
end JSP960.TrueFourCycle
