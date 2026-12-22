module

-- Unverified source: exact raw mixed and equal source slot charts.
public import TrueFourCycleRawProxyNativeSourceSlots
public import TrueFourCycleRawProxyGateSubtraction
@[expose] public section

/-! The positive product in the root equation is one common product on
all three output slots. In the one-gate history the two siblings may
be relabelled cyclically; this does not change the effective output
orientation, which retains its original deterministic swap. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter intervalIntegral
open scoped Topology BigOperators Interval
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem raw_proxy_sibling_product_refactor (F : Fin 3→ℝ) (i : Fin 3) :
    F (nativePhysicalRoleSwap i 1)*F (nativePhysicalRoleSwap i 2)=
      F (nativeNeutralRootPerm i)*F (nativeNeutralRootPerm.symm i) := by
  fin_cases i
  · change F 1*F 2=F 1*F 2
    rfl
  · change F 0*F 2=F 2*F 0
    exact mul_comm _ _
  · change F 1*F 0=F 0*F 1
    exact mul_comm _ _

theorem native_raw_proxy_mixed_gate_cells (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) {t s : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) (hst : s≤t)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hElig : Eligible (host (physicalCompleteGraph n) h) T) :
    let G := host (physicalCompleteGraph n) h
    let S := liveProposals (physicalCompleteOffers n) G
    let e := (nativeOrderedTriangleRoot T i).val
    let L := rawProxyNativeL n T
    rawGateMixedMean (S.erase T) T G e t s =
      L i h t*(L (nativeNeutralRootPerm i) h s*L (nativeNeutralRootPerm.symm i) h s)+
      rawProxyNativeΨ n T i h t s+L i h t*rawProxyNativeC n T i h s+
      nativeSourceMixedError n T (nativePhysicalRoleSwap i) t s h := by
  intro G S e L
  let ρ := nativePhysicalRoleSwap i
  have hA := native_actual_mixed_time_forcing_is_connected n T ρ hst h
  have hB := native_raw_proxy_effective_source_literal n T i h ht hs hGood hElig
  have hGuard : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      Eligible (host (physicalCompleteGraph n) h) T := ⟨hGood,hElig⟩
  unfold nativeActualMixedTimeForcing at hA
  dsimp only at hA
  rw [ite_eq_left hGuard] at hA
  have hρ0 : ρ 0 = i := by simp [ρ,nativePhysicalRoleSwap]
  have hA' :
      rawGateMixedMean (S.erase T) T G e t s-
        L i h t*(L (ρ 1) h s*L (ρ 2) h s) =
      nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (nativeGateCutoffs t s) h := by
    simpa only [L,rawProxyNativeL,G,S,e,native_physical_role_swap_reads_actual_slot,
      nativeGateRootOrder,Function.comp_apply,mul_assoc,hρ0]
      using hA
  have hSib : L (ρ 1) h s * L (ρ 2) h s =
      L (nativeNeutralRootPerm i) h s * L (nativeNeutralRootPerm.symm i) h s :=
    raw_proxy_sibling_product_refactor (fun j=>L j h s) i
  rw [hSib] at hA'
  unfold nativeSourceMixedError
  rw [hB]
  change _ = L i h t*(L (nativeNeutralRootPerm i) h s*L (nativeNeutralRootPerm.symm i) h s)+_+_*_+
    (nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (nativeGateCutoffs t s) h-
      (_+L i h t*_))
  linarith only [hA']

theorem native_raw_proxy_equal_gate_cells (n : ℕ) (T : Offer) (i : Fin 3)
    (h : PrefixTrace (lowerCommonSteps n)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hElig : Eligible (host (physicalCompleteGraph n) h) T) :
    let G := host (physicalCompleteGraph n) h
    let S := liveProposals (physicalCompleteOffers n) G
    let L := fun j =>rawProxyNativeL n T j h t
    gateEligibilityMean (S.erase T) G T t =
      L 0*L 1*L 2+rawProxyNativeΨ n T i h t t+L i*rawProxyNativeC n T i h t+
        nativeSourceOrderedEqualError n T (nativePhysicalRoleSwap i) t h := by
  intro G S L
  let ρ := nativePhysicalRoleSwap i
  have hB := native_raw_proxy_effective_source_literal n T i h ht ht hGood hElig
  have hA := native_actual_equal_forcing_is_connected_same_order n T ρ t h
  have hGuard : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧
      Eligible (host (physicalCompleteGraph n) h) T := ⟨hGood,hElig⟩
  unfold nativeActualEqualTimeForcing at hA
  dsimp only at hA
  rw [ite_eq_left hGuard] at hA
  have hA' :
      gateEligibilityMean (S.erase T) G T t-L 0*L 1*L 2 =
        nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (fun _=>t) h := hA
  have hdiag : nativeGateCutoffs t t=(fun _=>t) := by funext j; fin_cases j <;> rfl
  rw [hdiag] at hB
  unfold nativeSourceOrderedEqualError
  rw [hB]
  change _ = L 0*L 1*L 2+_+_*_+
    (nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (fun _=>t) h-(_+_*_))
  linarith only [hA']

#print axioms native_raw_proxy_mixed_gate_cells
#print axioms native_raw_proxy_equal_gate_cells
end
end JSP960.TrueFourCycle
