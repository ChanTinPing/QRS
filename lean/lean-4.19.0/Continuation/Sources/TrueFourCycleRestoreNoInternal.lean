module

public import TrueFourCycleRestoreDiamondOrdered
public import BookJointSurvivalOrderLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open Finset
open scoped BigOperators Classical
noncomputable section

theorem restore_raw_empty_internal {n : ℕ} (T : Finset Offer) (g : Graph) (q : ℝ)
    (a b c d : Fin n) (h : ∀ U∈suffixCatalog T g,nativeRimInternal a b c d U=false) :
    nativeRimRestoreTerm T g q a b c d=0 := by
  have hFilter (r : SuffixRanks T g) :
      (rankList r).filter (fun U=> !nativeRimInternal a b c d U)=rankList r := by
    apply List.filter_eq_self.mpr
    intro U hU
    have hM := (rankList_perm_roster
      (show (suffixCatalog T g).Nodup from Finset.nodup_toList _) r).mem_iff.mp hU
    simp only [h U hM,Bool.not_false]
  have hEqual (r : SuffixRanks T g) (i : Fin 4) :
      nativeRimOffReadout T g a b c d r i=terminalRimReadout T g (nativeRimEdges a b c d) r i := by
    unfold nativeRimOffReadout nativeRimOffGraph terminalRimReadout suffixTerminal
    rw [hFilter]
    rfl
  unfold nativeRimRestoreTerm
  unfold mean
  apply Finset.sum_eq_zero
  intro r _
  simp only [hEqual,sub_self,mul_zero]

/-- Among any three vertices of the rim, two belong to the same pair
    {a,c} or {b,d}; hence an internal *eligible* face requires a live
    chord, even if some of the other rim edges are missing. -/
theorem restore_internal_live_forces_chord {n : ℕ} (a b c d : Fin n) (g : Graph) (T : Offer)
    (hIn : nativeRimInternal a b c d T=true) (hLive : Eligible g T) :
    edge a.val c.val∈g ∨ edge b.val d.val∈g := by
  let W : Finset ℕ := {a.val,b.val,c.val,d.val}
  let L : Finset ℕ := {a.val,c.val}
  let R : Finset ℕ := {b.val,d.val}
  have hSide {x : ℕ} (hx : x∈W) : x∈L ∨ x∈R := by
    unfold W at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [L,R]
  have hInt : faceVerts T ⊆ W := of_decide_eq_true hIn
  have hX := hSide (hInt (show T.a∈faceVerts T by simp [faceVerts]))
  have hY := hSide (hInt (show T.b∈faceVerts T by simp [faceVerts]))
  have hZ := hSide (hInt (show T.c∈faceVerts T by simp [faceVerts]))
  have hL {x y : ℕ} (hx : x∈L) (hy : y∈L) (hne : x≠y) (hm : edge x y∈g) :
      edge a.val c.val∈g := by
    simp only [L,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact (hne rfl).elim | exact hm | simpa only [edge_comm] using hm
  have hR {x y : ℕ} (hx : x∈R) (hy : y∈R) (hne : x≠y) (hm : edge x y∈g) :
      edge b.val d.val∈g := by
    simp only [R,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact (hne rfl).elim | exact hm | simpa only [edge_comm] using hm
  have hT₁ : edge T.a T.b∈g := by
    apply eligible_iff_edges.mp hLive
    rw [edge_of_le T.ab.le]
    simp [Offer.edges]
  have hT₂ : edge T.b T.c∈g := by
    apply eligible_iff_edges.mp hLive
    rw [edge_of_le T.bc.le]
    simp [Offer.edges]
  have hT₃ : edge T.a T.c∈g := by
    apply eligible_iff_edges.mp hLive
    rw [edge_of_le (T.ab.trans T.bc).le]
    simp [Offer.edges]
  rcases hX with hx|hx <;> rcases hY with hy|hy <;> rcases hZ with hz|hz
  all_goals first
    | exact Or.inl (hL hx hy T.ab.ne hT₁)
    | exact Or.inl (hL hy hz T.bc.ne hT₂)
    | exact Or.inl (hL hx hz (T.ab.trans T.bc).ne hT₃)
    | exact Or.inr (hR hx hy T.ab.ne hT₁)
    | exact Or.inr (hR hy hz T.bc.ne hT₂)
    | exact Or.inr (hR hx hz (T.ab.trans T.bc).ne hT₃)

theorem restore_raw_no_diagonal_zero {n : ℕ} (T : Finset Offer) (g : Graph) (q : ℝ)
    (a b c d : Fin n) (hac : edge a.val c.val∉g) (hbd : edge b.val d.val∉g) :
    nativeRimRestoreTerm T g q a b c d=0 := by
  apply restore_raw_empty_internal
  intro U hU
  cases h : nativeRimInternal a b c d U
  · rfl
  · rcases restore_internal_live_forces_chord a b c d g U h (c4_suffix_catalog_eligible T g U hU) with hA|hB
    · exact (hac hA).elim
    · exact (hbd hB).elim

end
end JSP960.TrueFourCycle
