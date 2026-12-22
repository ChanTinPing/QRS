module

public import TrueFourCycleNativeExteriorNamedSupport
public import TrueFourCycleNativeLateOrdinaryEffectiveCanonicalDisabled
@[expose] public section

/-! Complete ordinary and named exterior payment for the actual
seed-disabled tetrahedron. The accepted prefix is still original
and the two marker families use one literal catalogue and depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeTetraDisabledFullExteriorAtPrefix (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T₀
  let q := nativeTerminalDepth n
  let B := 2*q
  let seed := tetraNamedSeed V.val
  let ban := tetraNamedBan seed os
  if hh : traceGood (nativeC4Strong n) 0 g h ∧ seed⊆G.toFinset then
    let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) B ⟨(roots i).val,hh.2 (roots i).property⟩
    let μ : Measure (ScopeKeys G os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    ∑ u,(μ (effectiveCoreExteriorEvent (seed_disabled_catalog_eligible all G T₀) seed V.val ban
      (Fintype.equivFin _) (Fintype.equivFin _) q r t u)).toReal
  else 0

set_option maxHeartbeats 22000000 in
theorem native_tetra_disabled_full_exterior_le_ordinary_plus_named
    (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeTetraDisabledFullExteriorAtPrefix n T₀ V roots t h≤
      actualTetraDisabledEffectiveLossAtPrefix n T₀ V roots t h+
        ∑ p : ↑(tetraNativeNamedRoster n V),nativeTetraDisabledDeclaredLoss n T₀ V roots t p.val h := by
  classical
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let G := host g h
  let os := seedDisabledCatalog all G T₀
  let q := nativeTerminalDepth n
  let B := 2*q
  let seed := tetraNamedSeed V.val
  let ban := tetraNamedBan seed os
  have hN (p : Offer) : 0≤nativeTetraDisabledDeclaredLoss n T₀ V roots t p h := by
    unfold nativeTetraDisabledDeclaredLoss
    split <;> positivity
  by_cases hGood : traceGood (nativeC4Strong n) 0 g h ∧ seed⊆G.toFinset
  · let r (i : Fin 3) := nativeTerminalRoot (g:=G) (os:=os) B ⟨(roots i).val,hGood.2 (roots i).property⟩
    let init := seed_disabled_catalog_eligible all G T₀
    let M : Measure (ScopeKeys G os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let ord : EffectiveScopedBase G os B ban≃Fin (Fintype.card (EffectiveScopedBase G os B ban)) :=
      Fintype.equivFin _
    have hParts := native_effective_exterior_split init seed V.val ban phys ord q r t
      (by change (r 0).focus.card≤1; simp [r,nativeTerminalRoot,rootCall])
    unfold nativeTetraDisabledFullExteriorAtPrefix actualTetraDisabledEffectiveLossAtPrefix
    dsimp only
    rw [dite_eq_left hGood,dite_eq_left hGood]
    refine hParts.trans (add_le_add_right ?_ _)
    let S := Finset.univ.filter (fun w : OfferType os=>w.val∈ban)
    let R := tetraNativeNamedRoster n V
    let pay (p : Offer) := nativeTetraDisabledDeclaredLoss n T₀ V roots t p h
    have hMap : S.image Subtype.val⊆R := by
      intro p hp
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
      have hBan := (Finset.mem_filter.mp hw).2
      have hE : faceEdges w.val⊆seed :=
        (mem_tetraNamedBan (List.mem_toFinset.mp w.property)).mp hBan
      have hFull : w.val∈(suffixCatalog all G).toFinset :=
        List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mp (List.mem_toFinset.mp w.property)).1
      rw [show (suffixCatalog all G).toFinset=liveProposals all G by simp [suffixCatalog]] at hFull
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFull).1,
        face_edges_in_tetra_seed_imply_vertices_subset hE⟩
    let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
    let : IsProbabilityMeasure M := by unfold M PriorityClockLaw.clockMeasure; infer_instance
    have hLocal (w : OfferType os) :
        (M (namedEffectiveStoppedBraceLoss init seed V.val ban phys ord q r t w)).toReal≤pay w.val := by
      have hAct : nativeTetraDisabledDeclared n T₀ V w.val h := ⟨hGood.1,hGood.2,w.property⟩
      unfold pay nativeTetraDisabledDeclaredLoss
      rw [dite_eq_left hAct]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      intro x hx
      exact hx.1
    calc
      (∑ w∈S,(M (namedEffectiveStoppedBraceLoss init seed V.val ban phys ord q r t w)).toReal)≤
          ∑ w∈S,pay w.val := Finset.sum_le_sum (fun w _=>hLocal w)
      _ = ∑ p∈S.image Subtype.val,pay p :=
        (Finset.sum_image (fun _ _ _ _ hEq=>Subtype.val_injective hEq)).symm
      _ ≤ ∑ p∈R,pay p := Finset.sum_le_sum_of_subset_of_nonneg hMap (fun p _ _=>hN p)
      _ = ∑ p : ↑R,pay p.val := by rw [Finset.sum_coe_sort]
  · unfold nativeTetraDisabledFullExteriorAtPrefix actualTetraDisabledEffectiveLossAtPrefix
    dsimp only
    rw [dite_eq_right hGood,dite_eq_right hGood,zero_add]
    exact Finset.sum_nonneg (fun _ _=>hN _)

def nativeTetraDisabledFullExteriorPrefixMass (n : ℕ) (T₀ : Offer) (V : TetraNativeV n)
    (roots : Fin 3→↑(tetraNamedSeed V.val)) (t : Fin 3→ℝ) : ℝ :=
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  ∑ h∈Q.outcomes,Q.weight h*nativeTetraDisabledFullExteriorAtPrefix n T₀ V roots t h

set_option maxHeartbeats 9000000 in
theorem eventually_native_tetra_disabled_full_exterior :
    ∀ᶠ n : ℕ in atTop,∀ (T₀ : Offer) (V : Fin n→TetraNativeV n)
      (roots : ∀ i,Fin 3→↑(tetraNamedSeed (V i).val)) (t : Fin n→Fin 3→ℝ),
      (∑ i : Fin n,nativeTetraDisabledFullExteriorPrefixMass n T₀ (V i) (roots i) (t i))≤
        5*(n:ℝ)^(-9/4:ℝ)+14*(n:ℝ)^(-19:ℝ) := by
  filter_upwards [eventually_real_tetra_disabled_ordinary_effective_stopped_loss,
    eventually_canonical_tetra_disabled_named_rejection] with n hO hN
  intro T₀ V roots t
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  have hEach (i : Fin n) :
      nativeTetraDisabledFullExteriorPrefixMass n T₀ (V i) (roots i) (t i)≤
      actualTetraDisabledEffectivePrefixMass n T₀ (V i) (roots i) (t i)+
        ∑ p : ↑(tetraNativeNamedRoster n (V i)),
          nativeTetraDisabledDeclaredPrefixMass n T₀ (V i) (roots i) (t i) p.val := by
    unfold nativeTetraDisabledFullExteriorPrefixMass actualTetraDisabledEffectivePrefixMass
      nativeTetraDisabledDeclaredPrefixMass
    change (∑ h∈Q.outcomes,Q.weight h*nativeTetraDisabledFullExteriorAtPrefix n T₀ (V i) (roots i) (t i) h)≤_
    rw [Finset.sum_comm (s := (Finset.univ : Finset ↑(tetraNativeNamedRoster n (V i))))
      (t := Q.outcomes) (f := fun p h => Q.weight h * nativeTetraDisabledDeclaredLoss n T₀ (V i)
        (roots i) (t i) p.val h), ←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [←Finset.mul_sum,←mul_add]
    exact mul_le_mul_of_nonneg_left
      (native_tetra_disabled_full_exterior_le_ordinary_plus_named n T₀ (V i) (roots i) (t i) h)
      (Q.weight_nonneg h hh)
  refine (Finset.sum_le_sum (fun i _=>hEach i)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [hO T₀ V roots t,hN T₀ V roots t]

end
end JSP960.TrueFourCycle
