module

public import TrueFourCycleNativeLatePairedLanes
@[expose] public section

/-! The three-root version also covers a tetrahedral core:
under the one common raw cutoff, a nonzero product brace
has the actual first active leg and one of the other two.
No disjointness of their seed resources is imposed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B d : ℕ}

set_option maxHeartbeats 3900000 in
theorem actual_induced_core_three_root_brace_declared_lanes
    (hinit : ∀ T∈os,Eligible g T) (ban : Finset Offer)
    (seed : Finset Edge) (seen : Finset ℕ) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban ↔ faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Bool→ℝ) (num : EffectiveScopedBase g os B ban≃Fin d)
    (i : Fin d) (q : ℕ) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) :
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    (∀ j s,¬RawReach (ch s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace i (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    declaredScoredLane hinit seed ban (num.symm i) q q
      (ch (scopedFullSelector num i false)) (ch (scopedFullSelector num i true)) (r 0) (t 0) ∧
    ∃ j : Fin 3,j≠0∧declaredScoredLane hinit seed ban (num.symm i) q q
      (ch (scopedPrefixSelector num (i.val+1))) (ch (scopedPrefixSelector num i.val)) (r j) (t j) := by
  classical
  intro ch cat next key f hRaw hNon
  let base := hybrid (ordinalMasterTape num x) d
  let swap := hybrid (pointSwap i (ordinalMasterTape num x)) d
  let plus := hybrid (ordinalMasterTape num x) (i.val+1)
  let minus := hybrid (ordinalMasterTape num x) i.val
  have hF : f 0 base≠f 0 swap := by
    intro h
    apply hNon
    unfold activePassiveBrace leftDiff
    change ((f 0 base-f 0 swap)*_) = 0
    rw [h,sub_self,zero_mul]
  have hG : f 1 plus≠f 1 minus ∨ f 2 plus≠f 2 minus := by
    by_contra! h
    apply hNon
    unfold activePassiveBrace pivotDiff
    change _ * ((f 1 plus-f 1 minus)*f 2 plus+f 1 minus*(f 2 plus-f 2 minus))=0
    rw [h.1,h.2,sub_self,sub_self,zero_mul,mul_zero,add_zero,mul_zero]
  have hA₀ : base=ch (scopedFullSelector num i false)∘num.symm :=
    funext (ordinal_telescope_full_original_lane num x i)
  have hA₁ : swap=ch (scopedFullSelector num i true)∘num.symm :=
    funext (ordinal_telescope_full_swapped_lane num x i)
  have hB₀ : plus=ch (scopedPrefixSelector num (i.val+1))∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x (i.val+1))
  have hB₁ : minus=ch (scopedPrefixSelector num i.val)∘num.symm :=
    funext (ordinal_telescope_prefix_lane num x i.val)
  refine ⟨routed_declared_lane_from_ordinal_flip hinit seed ban seen hAll hBan num i x _ _
    (scoped_full_selectors_agree_off_current_pivot num i) q hCap (r 0) (hFocus 0) (hStart 0)
      (hSup 0) (t 0) (hRaw 0) (hA₀ ▸ hA₁ ▸ hF),?_⟩
  have hRun (j : Fin 3) (hj : f j plus≠f j minus) :
      declaredScoredLane hinit seed ban (num.symm i) q q
        (ch (scopedPrefixSelector num (i.val+1))) (ch (scopedPrefixSelector num i.val)) (r j) (t j) :=
    routed_declared_lane_from_ordinal_flip hinit seed ban seen hAll hBan num i x _ _
      (scoped_prefix_selectors_agree_off_current_pivot num i) q hCap (r j) (hFocus j) (hStart j)
      (hSup j) (t j) (hRaw j) (hB₀ ▸ hB₁ ▸ hj)
  exact hG.elim (fun h=>⟨1,by decide,hRun 1 h⟩) (fun h=>⟨2,by decide,hRun 2 h⟩)

end
end JSP960.TrueFourCycle
