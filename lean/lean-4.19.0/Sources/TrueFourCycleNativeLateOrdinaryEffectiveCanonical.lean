module

public import TrueFourCycleNativeLateOrdinaryEffectiveLoss
public import TrueFourCycleNativeLateEndpointWidth
public import TrueFourCycleNativeLateFullScopedRawRate
@[expose] public section

/-! Remove the arbitrary host configuration from the ordinary
tetra exterior bound. Sources are the actual accepted complete-
graph prefix, actual supported roots, and the same integer cut
used by the other terminal chart sectors. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def actualTetraEffectiveLossAtPrefix (n : ℕ) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := suffixCatalog all G
  let q := nativeTerminalDepth n
  let B := 2*q
  let seed := tetraNamedSeed V.val
  let ban := tetraNamedBan seed os
  if hh : traceGood (nativeC4Strong n) 0 g h ∧ seed⊆G.toFinset then
    let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) B ⟨(roots i).val,hh.2 (roots i).property⟩
    ∑ u : EffectiveScopedBase G os B ban,
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (ordinaryEffectiveStoppedBraceLoss (c4_suffix_catalog_eligible all G) seed V.val ban
          (Fintype.equivFin _) (Fintype.equivFin _) q r t u)).toReal
  else 0

def actualTetraEffectivePrefixMass (n : ℕ) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h∈Q.outcomes,Q.weight h*actualTetraEffectiveLossAtPrefix n V roots t h

set_option maxHeartbeats 18000000 in
theorem eventually_real_tetra_ordinary_effective_stopped_loss :
    ∀ᶠ n : ℕ in atTop,∀ (V : Fin n→TetraNativeV n)
      (roots : ∀ i,Fin 3→↑(tetraNamedSeed (V i).val)) (t : Fin n→Fin 3→ℝ),
      (∑ i : Fin n,actualTetraEffectivePrefixMass n (V i) (roots i) (t i))≤
        (n:ℝ)^(-9/4:ℝ)+6*(n:ℝ)^(-19:ℝ) := by
  classical
  filter_upwards [eventually_real_tetra_ordinary_exterior_loss,eventually_common_raw_tape_reachable_tail 19,
    eventually_canonical_native_C4_handoff,eventually_ge_atTop (1:ℕ)] with n hSum hTail hPhys hn
  intro V roots t
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let Q := prefixLaw all H g
  let q := nativeTerminalDepth n
  let row := sharedUpperRows n
  let cost := (3*(row:ℝ)+1)^q*(6*(6*(row:ℝ))^q/(q.factorial:ℝ))
  have hCost : 0≤cost := by unfold cost; positivity
  have hEach (i : Fin n) : actualTetraEffectivePrefixMass n (V i) (roots i) (t i)≤
      actualTetraOrdinaryPrefixMass n (V i) (roots i) (t i)+cost := by
    unfold actualTetraEffectivePrefixMass actualTetraOrdinaryPrefixMass
    change (∑ h∈Q.outcomes,Q.weight h*_) ≤ (∑ h∈Q.outcomes,Q.weight h*_) + cost
    rw [←show (∑ h∈Q.outcomes,Q.weight h*cost)=cost by rw [←Finset.sum_mul,Q.total,one_mul],
      ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
    let seed := tetraNamedSeed (V i).val
    let G := host (physicalCompleteGraph n) h
    let os := suffixCatalog all G
    let ban := tetraNamedBan seed os
    by_cases hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h ∧ seed⊆G.toFinset
    · have hEnd : nativeC4Strong n H G := by
        simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood.1
      have hG : NativeTerminalEndpoint n nativeC4CutA all G :=
        (hPhys _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
      let r (j : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) (2*q) ⟨(roots i j).val,hGood.2 (roots i j).property⟩
      let hw : ∀ T∈os.toFinset,Eligible G T := fun T hT=>
        c4_suffix_catalog_eligible all G T (List.mem_toFinset.mp hT)
      let hV : ∀ T∈(trimOffers os ban).toFinset,Eligible G T := fun T hT=>
        c4_suffix_catalog_eligible all G T ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1
      let hCanon : ∀ e∈G.toFinset,e.1<e.2 := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
      have hW := real_endpoint_physical_subcatalogue_width hG native_c4_cut_a_pos.le hn os.toFinset
        hw (Finset.Subset.rfl)
      have hX := real_endpoint_physical_subcatalogue_width hG native_c4_cut_a_pos.le hn
        (trimOffers os ban).toFinset hV
        (fun T hT=>List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp hT)).1)
      have hBound := actual_ordinary_effective_raw_guards_pay_only_reachable
        (c4_suffix_catalog_eligible all G) seed (V i).val ban hCanon (tetraNamedSeed_induced hCanon hGood.2)
        (fun T hT=>mem_tetraNamedBan hT) (Fintype.equivFin _) (Fintype.equivFin _) q row r (t i)
        (fun j=>by rw [nativeTerminalRoot_focus]; exact Finset.singleton_subset_iff.mpr (roots i j).property)
        (fun _=>rfl) (fun j=>by change (r j).focus.card≤1; simp [r,nativeTerminalRoot,rootCall]) hw hV hW hX
      unfold actualTetraEffectiveLossAtPrefix actualTetraOrdinaryLossAtPrefix
      dsimp only
      rw [dite_eq_left hGood,dite_eq_left hGood]
      exact hBound
    · unfold actualTetraEffectiveLossAtPrefix actualTetraOrdinaryLossAtPrefix
      dsimp only
      rw [dite_eq_right hGood,dite_eq_right hGood,zero_add]
      exact hCost
  refine (Finset.sum_le_sum (fun i _=>hEach i)).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (hSum V roots t) hTail

end
end JSP960.TrueFourCycle
