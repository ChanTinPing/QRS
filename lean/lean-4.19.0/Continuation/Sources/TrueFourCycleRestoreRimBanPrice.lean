module

public import TrueFourCycleRestoreNativeZeroExtra
public import TrueFourCycleSeedDisabledCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem restore_rim_labels_card {n : ℕ} (a b c d : Fin n) :
    (restoreRimVertices a b c d).card≤4 := by
  unfold restoreRimVertices
  exact (card_insert_le a.val _).trans
    (Nat.add_le_add_right ((card_insert_le b.val _).trans
      (Nat.add_le_add_right ((card_insert_le c.val _).trans_eq (by simp)) 1)) 1)

theorem restore_rim_seed_sparse_four {n : ℕ} (a b c d : Fin n) (g : Graph) (U : Finset ℕ) :
    (JSP960.BookJointSurvival.within U (restoreRimSeed g a b c d)).card≤4*U.card := by
  classical
  have hS : JSP960.BookJointSurvival.within U (restoreRimSeed g a b c d) ⊆
      U ×ˢ restoreRimVertices a b c d := by
    intro e he
    unfold JSP960.BookJointSurvival.within at he
    have ht := mem_filter.mp he
    have hi : e∈JSP960.BookJointSurvival.within (restoreRimVertices a b c d) g.toFinset := ht.1
    unfold JSP960.BookJointSurvival.within at hi
    exact mem_product.mpr ⟨ht.2.1,(mem_filter.mp hi).2.2⟩
  refine (card_le_card hS).trans ?_
  rw [card_product,Nat.mul_comm 4]
  exact Nat.mul_le_mul_left _ (restore_rim_labels_card a b c d)

def restoreRimBan {n : ℕ} (a b c d : Fin n) (os : List Offer) : Finset Offer := by
  classical
  exact os.toFinset.filter fun T=>nativeRimInternal a b c d T=true

theorem restore_rim_ban_card {n : ℕ} (a b c d : Fin n) (os : List Offer) :
    (restoreRimBan a b c d os).card≤16 := by
  classical
  have hP : (restoreRimBan a b c d os).card≤(restoreRimVertices a b c d).powerset.card := by
    apply card_le_card_of_injOn faceVerts
    · intro T hT
      exact mem_powerset.mpr (restore_internal_verts_subset a b c d T (mem_filter.mp hT).2)
    · intro T _ U _ h
      exact offer_eq_of_verts_eq h
  rw [card_powerset] at hP
  exact hP.trans (Nat.pow_le_pow_right (by norm_num) (restore_rim_labels_card a b c d))

theorem restore_exterior_eq_trim {n : ℕ} (a b c d : Fin n) (os : List Offer) :
    restoreExterior (nativeRimInternal a b c d) os = trimOffers os (restoreRimBan a b c d os) := by
  classical
  apply List.filter_congr
  intro T hT
  have hT' : T∈os.toFinset := List.mem_toFinset.mpr hT
  cases h : nativeRimInternal a b c d T <;>
    simp [restoreExterior,trimOffers,restoreRimBan,hT',h]

/-- A fixed internal mask, plus the geometric certificate's smaller variable ban,
    is paid on the full physical pool before trimming. -/
theorem restore_banned_private_trim {g : Graph} {os : List Offer} {B j J R : ℕ} {d η : ℝ}
    (h : BannedPrivateUpper g os B j d η (J+R)) (fixed : Finset Offer) (hFixed : fixed.card≤R) :
    BannedPrivateUpper g (trimOffers os fixed) B j d η J := by
  intro ban hb
  have hMore (e : Edge) (he : e∈g.toFinset) : (incidence (fixed∪ban) e).card≤J+R := by
    have hh : incidence (fixed∪ban) e ⊆ fixed∪incidence ban e := by
      intro T hT
      obtain ⟨hTu,hTi⟩ := mem_filter.mp hT
      rcases mem_union.mp hTu with hf|hb'
      · exact mem_union.mpr (Or.inl hf)
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb',hTi⟩))
    have hPaid := hb e he
    exact (card_le_card hh).trans ((card_union_le _ _).trans (by omega : fixed.card+(incidence ban e).card≤J+R))
  let Bound (L : List Offer) : Prop :=
    (∀ e : HostEdge g, (callMass (rootCall (os:=L) (L:=B) () {e}) j 1).toReal ≤
      (1+η)*benchmark d 1) ∧
    (∀ e f : HostEdge g, e≠f → ∀ T : Offer,T∉L.toFinset →
      e.val∈faceEdges T → f.val∈faceEdges T → ∀ v∈Set.Icc (0:ℝ) 1,
      (callMass (rootCall (os:=L) (L:=B) () {e,f}) j v).toReal≤(1+η)^2*weight d v)
  change Bound (trimOffers (trimOffers os fixed) ban)
  rw [trimOffers_twice]
  exact h (fixed∪ban) hMore

theorem restore_exterior_banned_private {n : ℕ} (a b c d : Fin n)
    {g : Graph} {os : List Offer} {B j J : ℕ} {D η : ℝ}
    (h : BannedPrivateUpper g os B j D η (J+16)) :
    BannedPrivateUpper g (restoreExterior (nativeRimInternal a b c d) os) B j D η J := by
  rw [restore_exterior_eq_trim]
  exact restore_banned_private_trim h _ (restore_rim_ban_card a b c d os)

end
end JSP960.TrueFourCycle
