module

public import TrueFourCycleNativeLateTetraNamedRoster
public import TrueFourCycleNativeLateNamedPivotEffectiveActualDisabled
public import TrueFourCycleNativeTetraDisabledBanned
@[expose] public section

/-! Tetra named-marker exterior on the original accepted-prefix
law, with the seed face disabled in the actual suffix catalogue
and logical capacity twice the query depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeTetraDisabledNamedHost {n : ℕ} (V : TetraNativeV n) (g : Graph) (T₀ : Offer)
    (hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g)
    (hSeed : tetraNamedSeed V.val⊆g.toFinset)
    (roots : Fin 3→{e // e∈tetraNamedSeed V.val}) (t : Fin 3→ℝ)
    (pivot : OfferType (seedDisabledCatalog (physicalCompleteOffers n) g T₀))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog (physicalCompleteOffers n) g T₀)
      (2*nativeTerminalDepth n) (nativeTerminalDepth n) (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) 40) :
    TetraNamedPivotHost Unit g (seedDisabledCatalog (physicalCompleteOffers n) g T₀)
      (2*nativeTerminalDepth n) (nativeTerminalDepth n) n (tetraNamedSeed V.val) V.val
      (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) where
  init := seed_disabled_catalog_eligible _ g T₀
  pivot := pivot
  r := fun i=>nativeTerminalRoot (2*nativeTerminalDepth n) ⟨(roots i).val,hSeed (roots i).property⟩
  t := t
  focus := by
    intro i
    rw [nativeTerminalRoot_focus]
    exact Finset.singleton_subset_iff.mpr (roots i).property
  start := fun _=>⟨rfl,rfl⟩
  canonical := fun e he=>hG.canonical e (List.mem_toFinset.mp he)
  bound := hG.bounded
  induced := tetraNamedSeed_induced (fun e he=>hG.canonical e (List.mem_toFinset.mp he)) hSeed
  kinds := fun T _=>tetraNamedSeed_kinds T
  localPrice := hLocal

theorem tetraNamedEffectiveDisabledPrefixMass_nonneg (n : ℕ) (T₀ : Offer) (V : TetraNativeV n) (cfg : TetraNativeDisabledCfg n T₀ V) :
    0≤tetraNamedEffectiveDisabledPrefixMass n T₀ V cfg := by
  classical
  unfold tetraNamedEffectiveDisabledPrefixMass
  apply Finset.sum_nonneg
  intro h hh
  apply mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
  split
  next _ => cases cfg h <;> simp only [le_refl,ENNReal.toReal_nonneg]
  next _ => exact le_rfl

set_option maxHeartbeats 2600000 in
theorem eventually_native_tetra_effective_disabled_roster :
    ∀ᶠ n : ℕ in atTop, ∀ (T₀ : Offer) (V : Fin n→TetraNativeV n),
      let T i := ↑(tetraNativeNamedRoster n (V i))
      ∀ (cfg : ∀ i : Fin n,T i→TetraNativeDisabledCfg n T₀ (V i)),
      (∑ i : Fin n,∑ p : T i,tetraNamedEffectiveDisabledPrefixMass n T₀ (V i) (cfg i p)) ≤
        (4:ℝ)*((n:ℝ)^(-9/4:ℝ)+2*(n:ℝ)^(-19:ℝ)) := by
  classical
  filter_upwards [eventually_native_tetra_named_disabled_effective_sum 4] with n h
  intro T₀ V T cfg
  let e (i : Fin n) : T i↪Fin 4 := Classical.choice
    (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin]; simpa only [T,Fintype.card_coe] using
        tetra_native_named_roster_card n (V i)))
  let step (i : Fin n) (j : Fin 4) : TetraNativeDisabledCfg n T₀ (V i) :=
    if hh : ∃ p,e i p=j then cfg i (Classical.choose hh) else fun _=>none
  have he (i : Fin n) (p : T i) : step i (e i p)=cfg i p := by
    unfold step
    let hh : ∃ q,e i q=e i p := ⟨p,rfl⟩
    rw [dite_eq_left hh,(e i).injective (Classical.choose_spec hh)]
  refine le_trans ?_ (h T₀ V step)
  apply Finset.sum_le_sum
  intro i _
  let F (j : Fin 4) := tetraNamedEffectiveDisabledPrefixMass n T₀ (V i) (step i j)
  calc
    _ = ∑ p : T i,F (e i p) := by simp only [F,he]
    _ = ∑ j ∈ Finset.univ.map (e i),F j := (Finset.sum_map _ _ _).symm
    _ ≤ ∑ j : Fin 4,F j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro j _ _
        exact tetraNamedEffectiveDisabledPrefixMass_nonneg n T₀ (V i) (step i j))

end
end JSP960.TrueFourCycle
