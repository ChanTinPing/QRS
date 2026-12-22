module

public import TrueFourCycleSignedRealPivot
@[expose] public section

/-! Genuine signed roots at a chosen cutoff; the bound on raw paths is separate from the logical capacity. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open Set
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

private theorem before_cutoff_prefix_short (R : List Offer) (c : Offer → ℝ)
    (hR : R.Nodup) (hc : InjOn c {u | u ∈ R})
    {t : ℝ} (ht : t ≤ 1) (hNo : ∀ u ∈ R, c u ≠ t) :
    prior c t (openedOrder R c 1) = openedOrder R c t := by
  rw [openedOrder_prefix hR c hc ht]
  unfold ChronologicalScan.prior
  rw [List.filter_append]
  have hA : ∀ u ∈ openedOrder R c t, decide (c u < t) = true := by
    intro u hu
    have h := (mem_openedOrder R c t u).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hNo u h.1))
  have hB : ∀ u ∈ (openedOrder R c 1).filter (fun u => decide (t < c u)),
      ¬ decide (c u < t) = true := by
    intro u hu h
    exact lt_asymm (of_decide_eq_true (List.mem_filter.mp hu).2) (of_decide_eq_true h)
  rw [List.filter_eq_self.mpr hA,List.filter_eq_nil_iff.mpr hB,List.append_nil]

def rootHasPhysicalPairedPivotAt {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (hinit : ∀ T ∈ S.toList, Eligible g T) {F : Finset Edge}
    (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (capacity cutoff : ℕ) (t : ℝ) (x y : Fin d → ℝ) : Prop :=
  let P := actualPresentation (SeedTag F) g S.toList capacity hinit
  let c := rootCall e {seedEmbed hF e}
  (∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      cutoff (queryClock label x ∘ P.kind) (queryClock label y ∘ P.kind)
      t (P.catalog c) path) ∨
  (∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      cutoff (queryClock label y ∘ P.kind) (queryClock label x ∘ P.kind)
      t (P.catalog c) path)

theorem actualRoot_difference_has_physicalPivotAt {d : ℕ} {S : Finset Offer}
    (label : Fin d ≃ S) (g : Graph) (hg : g.Nodup)
    (hinit : ∀ T ∈ S.toList, Eligible g T) {F : Finset Edge}
    (hF : F ⊆ g.toFinset) (e : SeedTag F) (i : Fin d)
    (capacity cutoff : ℕ) (t : ℝ) (ht : t ≤ 1) (x y : Fin d → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hx1 : ∀ j, x j ≤ 1) (hy1 : ∀ j, y j ≤ 1)
    (hxt : ∀ j, x j ≠ t) (hyt : ∀ j, y j ≠ t)
    (hAgree : ∀ j, j ≠ i → x j = y j)
    (hCapX : ¬ rawOfferWalkWithin S (queryClock label x) cutoff)
    (hCapY : ¬ rawOfferWalkWithin S (queryClock label y) cutoff)
    (hDiff : physicalRootFunction label g e.val t x ≠ physicalRootFunction label g e.val t y) :
    rootHasPhysicalPairedPivotAt label g hinit hF e i capacity cutoff t x y := by
  let P := actualPresentation (SeedTag F) g S.toList capacity hinit
  let c : Call (SeedTag F) g S.toList capacity := rootCall e {seedEmbed hF e}
  have hf : (P.data c).focus = {e.val} := seed_single_focus hF e
  have hpa : (P.data c).parent = none := rfl
  have hEq (v : Fin d → ℝ) (hv : Function.Injective v) (hn : ∀ j, v j ≠ t) :
      ChronologicalScan.focusAlive g (actualQueryOrder label v) (queryClock label v) (P.data c).focus t ↔
      e.val ∈ (scan g (openedOrder S.toList (queryClock label v) t)).1 := by
    rw [hf]
    unfold ChronologicalScan.focusAlive ChronologicalScan.untouched actualQueryOrder
    rw [before_cutoff_prefix_short S.toList (queryClock label v) (Finset.nodup_toList _)
      (queryClock_inj label v hv) ht]
    · simp
    · intro U hU
      have hU' := Finset.mem_toList.mp hU
      simpa only [queryClock,rosterClock,dite_eq_left hU'] using hn (label.symm ⟨U,hU'⟩)
  have hOcc (a b : Fin d → ℝ) (ha : Function.Injective a) (hb : Function.Injective b)
      (ha1 : ∀ j, a j ≤ 1) (hb1 : ∀ j, b j ≤ 1)
      (hat : ∀ j, a j ≠ t) (hbt : ∀ j, b j ≠ t)
      (hAb : ∀ j, j ≠ i → a j = b j)
      (hCA : ¬ rawOfferWalkWithin S (queryClock label a) cutoff)
      (hCB : ¬ rawOfferWalkWithin S (queryClock label b) cutoff)
      (hA : e.val ∈ (scan g (openedOrder S.toList (queryClock label a) t)).1)
      (hB : e.val ∉ (scan g (openedOrder S.toList (queryClock label b) t)).1) :
      ∃ path, PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
        cutoff (queryClock label a ∘ P.kind) (queryClock label b ∘ P.kind)
        t (P.catalog c) path := by
    have h := physical_paired_pivot P hg (queryClock label a) (queryClock label b)
      (label i).val (queryClock_only_changed_type label i a b hAb)
      (actualQueryOrder label a) (actualQueryOrder label b)
      (actualQueryOrder_perm label a ha1) (actualQueryOrder_perm label b hb1)
      (openedOrder_sorted (Finset.nodup_toList _) _ (queryClock_inj label a ha) 1)
      (openedOrder_sorted (Finset.nodup_toList _) _ (queryClock_inj label b hb) 1)
      cutoff c t hpa
      (genuine_rawReach_excluded_by_offer_cap P (queryClock label a) cutoff c t
        (by simpa only [Finset.toList_toFinset] using hCA))
      (genuine_rawReach_excluded_by_offer_cap P (queryClock label b) cutoff c t
        (by simpa only [Finset.toList_toFinset] using hCB))
      ((hEq a ha hat).mpr hA) (fun h => hB ((hEq b hb hbt).mp h))
    simpa only [Finset.length_toList] using h
  change pind (e.val ∈ (scan g (openedOrder S.toList (queryClock label x) t)).1) ≠
    pind (e.val ∈ (scan g (openedOrder S.toList (queryClock label y) t)).1) at hDiff
  change (∃ _, _) ∨ (∃ _, _)
  by_cases ha : e.val ∈ (scan g (openedOrder S.toList (queryClock label x) t)).1 <;>
    by_cases hb : e.val ∈ (scan g (openedOrder S.toList (queryClock label y) t)).1
  · exact (hDiff (by simp only [pind,ha,hb,ite_true])).elim
  · exact Or.inl (hOcc x y hx hy hx1 hy1 hxt hyt hAgree hCapX hCapY ha hb)
  · exact Or.inr (hOcc y x hy hx hy1 hx1 hyt hxt (fun j h => (hAgree j h).symm) hCapY hCapX hb ha)
  · exact (hDiff (by simp only [pind,ha,hb,ite_false])).elim

end
end JSP960.TrueFourCycle
