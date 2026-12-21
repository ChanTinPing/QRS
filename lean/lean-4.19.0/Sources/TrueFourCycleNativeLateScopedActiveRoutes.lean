module

public import TrueFourCycleNativeLatePairedLanes
public import TrueFourCycleNativeLateSharedSuffixCount
@[expose] public section

/-! Actual nonzero effective braces supply two *routed* clock
paths with the original selectors. This also applies when the
declared core is tetrahedral or the old physical surface has
already met an unknown cross-triangle. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

structure ScopedActiveRoute (ban : Finset Offer)
    (x : ScopeKeys g os B ban Bool→ℝ) (target : EffectiveScopedBase g os B ban)
    (depth : ℕ) (c : Call Root g os B) (t : ℝ) where
  sx : EffectiveScopedBase g os B ban→Bool
  sy : EffectiveScopedBase g os B ban→Bool
  agree : ∀ a,a≠target → sx a=sy a
  path : List (RealRoutedEffectiveAddress Root g os ban B)
  route :
    let key := realRoutedEffectiveKey (Root:=Root) ban
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    PairedPivotPath (cat∘realRoutedEffectiveNext ban) key target depth
      (masterScoreSelector x sx∘key) (masterScoreSelector x sy∘key) t (cat (.inl c)) path

theorem ordinal_routed_leg_preserves_actual_scoped_selectors
    (ban : Finset Offer) (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d)
    (q : ℕ) (c : Call Root g os B) (t : ℝ)
    (a b : Fin d→ℝ) (s u : EffectiveScopedBase g os B ban→Bool)
    (hA : a=masterScoreSelector x s∘num.symm)
    (hB : b=masterScoreSelector x u∘num.symm)
    (hSame : ∀ z,z≠num.symm i → s z=u z)
    (h : RoutedBraceLeg ban num i q c t a b) :
    ∃ Z : ScopedActiveRoute ban x (num.symm i) q c t,
      (Z.sx=s ∧ Z.sy=u) ∨ (Z.sx=u ∧ Z.sy=s) := by
  obtain ⟨path,flip,hPath⟩ := h
  have hh (f : EffectiveScopedBase g os B ban→ℝ) :
      (f∘num.symm)∘num∘realRoutedEffectiveKey (Root:=Root) ban=
      f∘realRoutedEffectiveKey (Root:=Root) ban := by
    funext o
    simp
  cases flip
  · refine ⟨⟨s,u,hSame,path,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
    simpa only [Bool.false_eq_true,↓reduceIte,hA,hB,hh] using hPath
  · refine ⟨⟨u,s,fun z hz=>(hSame z hz).symm,path,?_⟩,Or.inr ⟨rfl,rfl⟩⟩
    simpa only [↓reduceIte,hA,hB,hh] using hPath

set_option maxHeartbeats 4400000 in
theorem actual_three_root_brace_has_two_scoped_active_routes
    (ban : Finset Offer) (x : ScopeKeys g os B ban Bool→ℝ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (i : Fin d) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    ∃ j : Fin 3,j≠0 ∧
      (∃ Z : ScopedActiveRoute ban x (num.symm i) q (r 0) (t 0),
        (Z.sx=scopedFullSelector num i false ∧ Z.sy=scopedFullSelector num i true) ∨
        (Z.sx=scopedFullSelector num i true ∧ Z.sy=scopedFullSelector num i false)) ∧
      (∃ Z : ScopedActiveRoute ban x (num.symm i) q (r j) (t j),
        (Z.sx=scopedPrefixSelector num (i.val+1) ∧ Z.sy=scopedPrefixSelector num i.val) ∨
        (Z.sx=scopedPrefixSelector num i.val ∧ Z.sy=scopedPrefixSelector num (i.val+1))) := by
  intro f hNon
  let z := ordinalMasterTape num x
  obtain ⟨hA,hB⟩ := nonzero_routed_brace_supplies_two_actual_legs_without_inducedness
    ban num i z q (r 0) (r 1) (r 2) (t 0) (t 1) (t 2) hNon
  have hFirst := ordinal_routed_leg_preserves_actual_scoped_selectors ban x num i q
    (r 0) (t 0) _ _ _ _
    (funext (ordinal_telescope_full_original_lane num x i))
    (funext (ordinal_telescope_full_swapped_lane num x i))
    (scoped_full_selectors_agree_off_current_pivot num i) hA
  have hOther (j : Fin 3) (h : RoutedBraceLeg ban num i q (r j) (t j)
      (hybrid z (i.val+1)) (hybrid z i.val)) :=
    ordinal_routed_leg_preserves_actual_scoped_selectors ban x num i q (r j) (t j) _ _ _ _
      (funext (ordinal_telescope_prefix_lane num x (i.val+1)))
      (funext (ordinal_telescope_prefix_lane num x i.val))
      (scoped_prefix_selectors_agree_off_current_pivot num i) h
  rcases hB with h|h
  · exact ⟨1,by decide,hFirst,hOther 1 h⟩
  · exact ⟨2,by decide,hFirst,hOther 2 h⟩

end
end JSP960.TrueFourCycle
