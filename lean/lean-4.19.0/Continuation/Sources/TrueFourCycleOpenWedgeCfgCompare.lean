module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExteriorMarkerCover
public import TrueFourCycleNativeConeRosterPayment
@[expose] public section

/-! One literal shared-cut cone configuration. Both the long-tail
bound and the short packed comparison use its real finite catalogue
with the same seed disabled, same roots and same horizons. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v m dOrd : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

abbrev OpenWedgeNativeConeCfg :=
  OpenWedgeAnchoredPrefixHost Root g os B q n row L v xs
    (conePathCore v xs) (conePathVertices v xs) ban κ

namespace OpenWedgeNativeConeCfg

theorem core_live (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) :
    conePathCore v xs⊆g.toFinset := by
  intro e he
  rw [←y.induced] at he
  exact (Finset.mem_filter.mp he).1

def spoke (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (i : Fin (L+1)) : HostEdge g :=
  ⟨coneSpoke v xs i,y.core_live (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))⟩

def rim (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (i : Fin L) : HostEdge g :=
  ⟨coneRim xs i,y.core_live (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))⟩

theorem ban_iff_named (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (U : Offer) (hU : U∈os) :
    U∈ban↔∃ j,(y.tau j).val=U := by
  rw [y.hBan U hU]
  refine ⟨y.namesExhaust U hU,?_⟩
  rintro ⟨j,rfl⟩
  exact y.tauSeed j

theorem named_injective (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) (hV : ∀ i,v≠xs i) :
    Function.Injective y.tau := by
  exact named_cone_offers_distinct v xs hV y.tau y.tauVerts

def effectiveScore (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
    (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ)) : ℝ :=
  if q<4*L then 0 else
    effectivePassiveConeMoment (fun _=>clockMeasure)
      (fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=B) ban (q/2-1) (nativePathPort y.spoke y.rim i))
      (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban (q/2-1) y.e₂) (y.t 0) (y.t 1) (y.t 2)

end OpenWedgeNativeConeCfg

set_option maxHeartbeats 18000000 in
theorem actual_native_cone_cfg_error_le_roster_cost_open_wedge [Fintype Root]
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i) (hL : 2≤L) (hMax : L≤2*q) (ht : ∀ i,y.t i≤1)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin dOrd) :
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(1/2:ℝ)*(∑ u : EffectiveScopedBase g os B ban,
      ∫ x,declaredEffectiveCoreBrace ban phys localOrd q y.r y.t u x ∂W)-y.effectiveScore|
        ≤nativeConeCellCost q row L := by
  classical
  intro W
  have hF₀ : (physicalCall (y.r 0)).focus={coneSpoke v xs 0} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall,y.h0]
  have hF₁ : (physicalCall (y.r 1)).focus={coneSpoke v xs (Fin.last L)} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall,y.h1]
  have hF₂ : (physicalCall (y.r 2)).focus={y.e₂.val} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall]
  have hP (i : Fin 3) : (y.r i).parent=none := (y.roots i).2.2
  unfold OpenWedgeNativeConeCfg.effectiveScore nativeConeCellCost
  by_cases hShort : q<4*L
  · rw [ite_eq_left hShort,ite_eq_left hShort,sub_zero,
      declared_effective_brace_sum_is_native_covariance ban phys localOrd q y.r y.t]
    exact actual_pre_stable_passive_cone_covariance_le_factorial y.init ban v xs hV y.tau y.tauVerts
      y.ban_iff_named (by omega) y.e₂ y.h2 (y.r 0) (y.r 1) (y.r 2) hF₀ hF₁ (hP 0) (hP 1)
      (y.singleFocus 0) (y.singleFocus 1) hF₂ (hP 2) (y.singleFocus 2)
      q (L/3) (by omega) (by omega) (y.t 0) (y.t 1) (y.t 2)
  · rw [ite_eq_right hShort,ite_eq_right hShort]
    let d := q/2-1
    have hD : d+1=q/2 := by dsimp [d]; omega
    have hDepth : d+1+L≤q := by omega
    have hClose := actual_short_cone_pivots_compare_effective y.init ban v xs hV (by omega)
      y.tau y.tauVerts (y.named_injective hV) y.ban_iff_named y.spoke y.rim (fun _=>rfl)
      (fun _=>rfl) y.e₂ y.h2 y.r hF₀ hF₁ hF₂ hP y.singleFocus d q hDepth y.t ht phys localOrd
    have hRaw := native_cone_depth_bad_measure_le (B:=B) ban row
      (fun T hT=>y.init T ((mem_trim_iff os ban T).mp (List.mem_toFinset.mp hT)).1)
      y.width (d+1) y.spoke y.rim y.e₂
    rw [hD] at hRaw hClose
    have hFin : (((2*L+2)*(3*row)^(q/2) : ℕ):ℝ≥0∞) *
        ((q/2).factorial:ℝ≥0∞)⁻¹≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by positivity))
    have hReal := ENNReal.toReal_mono hFin hRaw
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv] at hReal
    simp only [ENNReal.toReal_natCast] at hReal
    push_cast at hReal
    refine hClose.trans ?_
    rw [mul_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hReal.trans_eq (by ring)) (by norm_num)

end
end JSP960.TrueFourCycle
