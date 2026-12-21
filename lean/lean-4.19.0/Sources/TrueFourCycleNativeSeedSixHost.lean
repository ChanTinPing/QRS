module

public import TrueFourCycleSeedDisabledCalibration
public import TrueFourCycleNativeTerminalCanonicalNoise
@[expose] public section

/-! The genuine left-hand diagnostics of the disabled-triangle comparison
on the complete-graph model, at the common actual checkpoint. There is
no arbitrary configuration assumption at this endpoint. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeSeedScanRoot {g : Graph} {T : Offer} (all : Finset Offer) (B : ℕ)
    (hT : Eligible g T) (e : {e // e ∈ faceEdges T}) :
    Call Unit g (seedDisabledCatalog all g T) B :=
  nativeTerminalRoot B
    ⟨e.val,List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp e.property))⟩

theorem native_seed_scan_root_focus {g : Graph} {T : Offer} (all : Finset Offer) (B : ℕ)
    (hT : Eligible g T) (e : {e // e ∈ faceEdges T}) :
    (physicalCall (nativeSeedScanRoot all B hT e)).focus={e.val} :=
  nativeTerminalRoot_focus _ _

theorem native_seed_scan_root_covers {g : Graph} {T : Offer} (all : Finset Offer) (B : ℕ)
    (hT : Eligible g T) (e : {e // e ∈ faceEdges T}) :
    coversFocus (extraSupport (faceEdges T)) (physicalCall (nativeSeedScanRoot all B hT e)).focus := by
  rw [native_seed_scan_root_focus,triangleSeed_same_edges]
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  exact face_edge_endpoints e.property

def nativeSeedSixHost {g : Graph} {n : ℕ} {a eta : ℝ}
    (all : Finset Offer) (T : Offer) (hG : NativeTerminalEndpoint n a all g)
    (hT : Eligible g T)
    (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    ActualSixOverflowHost Unit g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) n 1 (faceEdges T) (extraSupport (faceEdges T)) (lowerCommonD n) eta where
  init := seed_disabled_catalog_eligible all g T
  d₀ := Fintype.card (OfferType (seedDisabledCatalog all g T))
  label := (Fintype.equivFin _).symm
  pivot := Fintype.equivFin _ pivot
  a := nativeSeedScanRoot all _ hT (roots 0)
  b := nativeSeedScanRoot all _ hT (roots 1)
  c := nativeSeedScanRoot all _ hT (roots 2)
  t₁ := horizons 0
  t₂ := horizons 1
  t₃ := horizons 2
  aCovers := native_seed_scan_root_covers all _ hT (roots 0)
  bCovers := native_seed_scan_root_covers all _ hT (roots 1)
  cCovers := native_seed_scan_root_covers all _ hT (roots 2)
  aParent := rfl
  bParent := rfl
  cParent := rfl
  aDepth := by change _+0≤_+1; omega
  bDepth := by change _+0≤_+1; omega
  cDepth := by change _+0≤_+1; omega
  canonical := fun e he => hG.canonical e (List.mem_toFinset.mp he)
  seedInside := (triangleSeed_initial_within g T hG.canonical hT).symm ▸ Finset.Subset.rfl
  enabled := seed_disabled_catalog_enabled all g T
  aSeed := by rw [native_seed_scan_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 0).property
  bSeed := by rw [native_seed_scan_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 1).property
  cSeed := by rw [native_seed_scan_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 2).property
  offers := (seedDisabledCatalog all g T).toFinset
  offersComplete := fun _ => List.mem_toFinset.mpr
  bound := hG.bounded
  localPrice := hLocal

theorem native_seed_six_label_pivot {g : Graph} {n : ℕ} {a eta : ℝ}
    (all : Finset Offer) (T : Offer) (hG : NativeTerminalEndpoint n a all g)
    (hT : Eligible g T) (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    let S := nativeSeedSixHost all T hG hT roots horizons pivot hLocal
    S.label S.pivot = pivot := by
  exact (Fintype.equivFin _).symm_apply_apply pivot

def nativeSixWidth (n : ℕ) : ℕ := 45+16320*nativeTerminalDepth n

theorem native_six_width_cover (T : Offer) (n j : ℕ) (hJ : j≤40) :
    (faceEdges T).card+j+2*(2*((2*1+15)*j)*(6*nativeTerminalDepth n)+1) ≤ nativeSixWidth n := by
  rw [faceEdges_card]
  unfold nativeSixWidth
  have h := Nat.mul_le_mul_right (nativeTerminalDepth n) hJ
  nlinarith only [h,hJ]

theorem eventually_native_six_width :
    ∀ᶠ n : ℕ in atTop, (nativeSixWidth n:ℝ)≤(n:ℝ)^(1/500:ℝ) := by
  have hA := eventual_const_rpow_absorption (c:=32685) (a:=nativeTerminalTheta) (b:=(1/500:ℝ))
    (by norm_num [nativeTerminalTheta])
  filter_upwards [hA,eventually_ge_atTop (1:ℕ)] with n hAn hn
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hPow : 1≤(n:ℝ)^nativeTerminalTheta := Real.one_le_rpow hN (by norm_num [nativeTerminalTheta])
  have hC := Nat.ceil_lt_add_one (show 0≤(n:ℝ)^nativeTerminalTheta by positivity)
  refine le_trans ?_ hAn
  unfold nativeSixWidth nativeTerminalDepth
  push_cast
  linarith only [hPow,hC]

end
end JSP960.TrueFourCycle

