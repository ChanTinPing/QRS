module

-- Unverified source: literal effective half-braces and true omitted slot.
public import TrueFourCycleNativeRawHistorySource
public import TrueFourCycleRawProxyPhysicalRows
@[expose] public section

/-! These are the actual finite reference kernels for the proxy ODE.
The omitted mean multiplying the neutral source is the same
disabled-world marginal as in the raw gate equations. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def rawProxyNativeΨ (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    (t s : ℝ) : ℝ :=
  ∑ C∈nativeOwnedCoreRoster n (nativeTerminalDepth n),
    nativeEffectiveHalfBraceAtPrefix n T (nativeGateRootOrder T (nativePhysicalRoleSwap i))
      (native_gate_root_order_injective T (nativePhysicalRoleSwap i))
      (nativeGateCutoffs (rawProxyUnitClip t) (rawProxyUnitClip s)) h C

def rawProxyNativeC (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    (s : ℝ) : ℝ :=
  ∑ C∈nativeOwnedCoreRoster n (nativeTerminalDepth n),
    nativeEffectiveHalfBraceAtPrefix n T
      (nativeGateRootOrder T (nativePhysicalRoleSwap i) ∘ nativeNeutralRootPerm)
      ((native_gate_root_order_injective T (nativePhysicalRoleSwap i)).comp nativeNeutralRootPerm.injective)
      (nativeNeutralHorizons (nativeGateCutoffs (rawProxyUnitClip s) (rawProxyUnitClip s))) h C

def rawProxyNativeL (n : ℕ) (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n))
    (t : ℝ) : ℝ :=
  let G := host (physicalCompleteGraph n) h
  let S := liveProposals (physicalCompleteOffers n) G
  rawResourceMarginal (S.erase T) G (nativeOrderedTriangleRoot T i).val t

theorem native_disabled_first_mean_is_raw_proxy_L (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) (t : Fin 3→ℝ)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hElig : Eligible (host (physicalCompleteGraph n) h) T) :
    nativeDisabledFirstMeanAtPrefix n T (nativeGateRootOrder T (nativePhysicalRoleSwap i)) t h =
      rawProxyNativeL n T i h (t 0) := by
  have hGuard : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      Eligible (host (physicalCompleteGraph n) h) T := ⟨hGood,hElig⟩
  unfold nativeDisabledFirstMeanAtPrefix rawProxyNativeL
  dsimp only
  rw [ite_eq_left hGuard,physicalRootFunction_mean,native_physical_role_swap_reads_actual_slot,
    native_seed_disabled_finset_eq_erase]

theorem native_raw_proxy_effective_source_literal (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) {t s : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hElig : Eligible (host (physicalCompleteGraph n) h) T) :
    nativeEffectiveConnectedAtPrefix n T (nativeGateRootOrder T (nativePhysicalRoleSwap i))
      (native_gate_root_order_injective T (nativePhysicalRoleSwap i)) (nativeGateCutoffs t s) h =
      rawProxyNativeΨ n T i h t s+rawProxyNativeL n T i h t*rawProxyNativeC n T i h s := by
  unfold nativeEffectiveConnectedAtPrefix rawProxyNativeΨ rawProxyNativeC
  dsimp only
  rw [raw_proxy_unit_clip_eq ht,raw_proxy_unit_clip_eq hs,native_disabled_first_mean_is_raw_proxy_L n T i h _ hGood hElig]
  rfl

theorem eventually_native_raw_proxy_source_slots_continuous :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (i : Fin 3) (h : PrefixTrace (lowerCommonSteps n)),
      Continuous (fun z : ℝ×ℝ=>rawProxyNativeΨ n T i h z.1 z.2) ∧ Continuous (rawProxyNativeC n T i h) := by
  filter_upwards [eventually_native_effective_half_brace_continuousAt_below_two] with n hN
  intro T i h
  let r := nativeGateRootOrder T (nativePhysicalRoleSwap i)
  have hr := native_gate_root_order_injective T (nativePhysicalRoleSwap i)
  have hQ := raw_proxy_unit_clip_continuous
  let a (z : ℝ×ℝ) := nativeGateCutoffs (rawProxyUnitClip z.1) (rawProxyUnitClip z.2)
  let b (s : ℝ) :=
    nativeNeutralHorizons (nativeGateCutoffs (rawProxyUnitClip s) (rawProxyUnitClip s))
  have hA : Continuous a := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact hQ.comp continuous_fst
    · exact hQ.comp continuous_snd
    · exact hQ.comp continuous_snd
  have hB : Continuous b := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact hQ
    · exact hQ
    · exact continuous_const
  have hA₂ (z : ℝ×ℝ) (j : Fin 3) : a z j<2 := by
    fin_cases j
    · exact (raw_proxy_unit_clip_mem z.1).2.trans_lt (by norm_num)
    · exact (raw_proxy_unit_clip_mem z.2).2.trans_lt (by norm_num)
    · exact (raw_proxy_unit_clip_mem z.2).2.trans_lt (by norm_num)
  have hB₂ (s : ℝ) (j : Fin 3) : b s j<2 := by
    fin_cases j
    · exact (raw_proxy_unit_clip_mem s).2.trans_lt (by norm_num)
    · exact (raw_proxy_unit_clip_mem s).2.trans_lt (by norm_num)
    · norm_num [b,nativeNeutralHorizons]
  refine ⟨continuous_iff_continuousAt.mpr (fun z=>?_),continuous_iff_continuousAt.mpr (fun s=>?_)⟩
  · exact (hN T r hr h (a z) (hA₂ z)).comp hA.continuousAt
  · exact (hN T (r∘nativeNeutralRootPerm) (hr.comp nativeNeutralRootPerm.injective) h (b s) (hB₂ s)).comp hB.continuousAt

#print axioms native_raw_proxy_effective_source_literal
#print axioms eventually_native_raw_proxy_source_slots_continuous
end
end JSP960.TrueFourCycle
