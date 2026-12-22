module

public import TrueFourCycleNativeSeedPhysicalSigned
public import TrueFourCycleNativeSeedDirty
@[expose] public section

/-! The precise six capped histories carrying the dirty diagnostic are
from the signed physical triple telescope on the same priority tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

theorem native_seed_selected_capped_eq_physical {g : Graph} {os : List Offer} {d B k : ℕ}
    (hi : ∀ T∈os, Eligible g T) (hg : g.Nodup) (hos : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (e : HostEdge g) (t : ℝ) (ht : t≤1)
    (x : OfferType os×Fin 2→ℝ) (hR : seedSixRaw os k x)
    (hU : ∀ z,x z≤1) (hNo : ∀ z,x z≠t) (slot : Fin d→Bool) :
    let y := fun j => braceTape label x (j,slot j)
    braceScanRoot (actualPresentation Unit g os B hi) label k (nativeTerminalRoot B e) t y =
      physicalRootFunction label g e.val t y := by
  intro y
  have hy : Function.Injective y := by
    intro a b h
    have hh : braceTapeEquiv label (a,slot a) = braceTapeEquiv label (b,slot b) := hR.1 h
    exact congrArg Prod.fst ((braceTapeEquiv label).injective hh)
  apply native_seed_capped_scan_eq_physical hi hg hos label e t ht y hy
    (fun _ => hU _) (fun _ => hNo _)
  exact (brace_hybrid_slot_eq label i x slot).symm ▸ hR.2 (liftBracePick label i slot)

private theorem true_brace_swapped_pointwise {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : OfferType os × Fin 2 → ℝ) :
    hybrid (pointSwap i (braceTape label x)) d =
      fun j => braceTape label x (j,decide (j=i)) := by
  funext j
  have h : pointSwapIndex i (j,false) = (j,decide (j = i)) := by
    by_cases he : j = i
    · subst j
      simp [pointSwapIndex]
    · simp only [pointSwapIndex,he,decide_false]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hh; exact he (congrArg Prod.fst hh)
      · intro hh; exact he (congrArg Prod.fst hh)
  simp only [hybrid,j.isLt,ite_true,pointSwap_apply,h]

theorem native_seed_marked_brace_eq_physical {g : Graph} {os : List Offer} {d B k : ℕ}
    (hi : ∀ T∈os, Eligible g T) (hg : g.Nodup) (hos : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (e : Fin 3→HostEdge g) (t : Fin 3→ℝ)
    (ht : ∀ j,t j≤1) (x : OfferType os×Fin 2→ℝ) (hR : seedSixRaw os k x)
    (hU : ∀ z,x z≤1) (hNo : ∀ j z,x z≠t j) :
    let P := actualPresentation Unit g os B hi
    let F (j : Fin 3) := braceScanRoot P label k (nativeTerminalRoot B (e j)) (t j)
    let G (j : Fin 3) := physicalRootFunction label g (e j).val (t j)
    let X := braceTape label x
    activePassiveBrace i (F 0) (F 1) (F 2) X =
      activePassiveBrace i (G 0) (G 1) (G 2) X := by
  intro P F G X
  have h (j : Fin 3) (slot : Fin d→Bool) :
      F j (fun v => X (v,slot v)) = G j (fun v => X (v,slot v)) :=
    native_seed_selected_capped_eq_physical hi hg hos label i (e j) (t j) (ht j) x hR hU (hNo j) slot
  have hAll : hybrid X d = fun j => X (j,false) := by
    funext j
    simp only [hybrid,j.isLt,ite_true]
  have hSwap : hybrid (pointSwap i X) d = fun j => X (j,decide (j=i)) :=
    true_brace_swapped_pointwise label i x
  have hMid (j : Fin 3) (k : ℕ) : F j (hybrid X k)=G j (hybrid X k) :=
    h j (fun v => if v.val<k then false else true)
  unfold activePassiveBrace leftDiff pivotDiff
  rw [hAll,hSwap,h 0,h 0,hMid,hMid,hMid,hMid]

end
end JSP960.TrueFourCycle

