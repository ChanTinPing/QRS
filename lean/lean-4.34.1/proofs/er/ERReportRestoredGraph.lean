module

public import ERReportMarked
@[expose] public section

/-! Removing the actual star from the restored parent gives the exact
old graph and location tuple of the same physical attachment, not a
recovered graph projection that can depend on the hidden letters. -/
open scoped Classical
open Finset Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A}
    (R : Finset S) (r : S) (hr : r ∈ R) (k : A → ℕ)

def actual_old_graph (P : Pairing rev w) : Graph (OldSlots R) :=
  fun x y => P.adj x.val y.val

omit [Fintype A] in
theorem restored_old_graph_eq_cut
    (P : After rev (keptWord R w) (attachedWord R r w) k) :
    actual_old_graph R (restoreActualPairing R r hr k P) = P.val.cut.adj := by
  let E := splitPhysical R r hr
  have h (x : OldSlots R) : E.symm x.val = Sum.inl (Sum.inl x) := by
    apply E.injective
    rw [E.apply_symm_apply]
    rfl
  funext x y
  change (appendHoles P.val (nominatedWord r w)).adj (E.symm x.val) (E.symm y.val) =
    P.val.cut.adj x y
  rw [h,h]
  rfl

omit [Fintype A] in
theorem restored_sibling_locations_eq_links
    (P : After rev (keptWord R w) (attachedWord R r w) k) (x : OldSlots R) (j : SiblingSlots R r) :
    (restoreActualPairing R r hr k P).adj x.val j.val ↔ (P.val.links P.property.1).old j = x := by
  let E := splitPhysical R r hr
  have h (x : OldSlots R) : E.symm x.val = Sum.inl (Sum.inl x) := by
    apply E.injective
    rw [E.apply_symm_apply]
    rfl
  have a (j : SiblingSlots R r) : E.symm j.val = Sum.inl (Sum.inr j) := by
    apply E.injective
    rw [E.apply_symm_apply]
    rfl
  change (appendHoles P.val (nominatedWord r w)).adj (E.symm x.val) (E.symm j.val) ↔ _
  rw [h,a]
  change P.val.adj (Sum.inl x) (Sum.inr j) ↔ (P.property.1 j).choose = x
  exact ⟨fun h => Sum.inl.inj (P.val.unique (P.property.1 j).choose_spec (P.val.symm h)),
    fun h => h ▸ P.val.symm (P.property.1 j).choose_spec⟩

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.restored_old_graph_eq_cut
#print axioms Response.ERLower.ReportFixed.restored_sibling_locations_eq_links
