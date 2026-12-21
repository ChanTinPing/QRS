module

public import TrueFourCycleIndependentOffNativeMultipleRepeatInventoryRetag
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Reorder labels as needed to pay the first old chord. Only the
union of paid and continuation labels is relevant to the number
of pins available; no chronology on the original merged word is
asserted here. The paid labels are injectable, but may have been
listed again in the replay prefix. -/
theorem off_native_painted_defect_is_completion_debt
    (U : Finset ℕ) (φ : ℕ→ℕ) (V : Finset ℕ) (S W : List ℕ)
    (hS : S.toFinset⊆V) (hCount : V.card+W.length=U.card)
    (hCover : V∪W.toFinset=U.image φ) :
    offNativeRepeatDebt (V∪S.toFinset) W = U.card-(U.image φ).card := by
  classical
  have hV : V∪S.toFinset=V := Finset.union_eq_left.mpr hS
  rw [hV,offNativeRepeatDebt,hCover,add_comm W.length V.card,hCount]

/-- The paid prefix is an injection on exactly its s+2 formal slots,
not on the entire chart. Thus its image has full card even when
the completed chart has several aliases. -/
theorem off_native_paid_prefix_value_card {N s : ℕ}
    (P₀ : ℕ→Option (ℕ×Bool)) (x : Edge) (G : Graph)
    (f : DegreeGatePlanLabels N s) (hf : f∈degreeGatePaidPrefixRoster P₀ x G) :
    ((univ : Finset (Fin (s+2))).image fun j=>(f j).val).card = s+2 := by
  classical
  have hF : Function.Injective f := (mem_filter.mp hf).2.1
  rw [Finset.card_image_of_injOn (fun a _ b _ hab=>hF (Fin.ext hab))]
  simp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
