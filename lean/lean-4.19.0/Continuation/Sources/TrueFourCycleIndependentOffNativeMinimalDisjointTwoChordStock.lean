module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOldAnchorInterval
public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordBand
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Lift an already selected completion to the two-extra inventory:
the added real chord is read on its original paid prefix, and none
of the follow-up live choices, original physical mark, or tag bits
are changed. -/
theorem off_native_actual_paid_inventory_add_second_chord
    (N s J : ℕ) (A : Finset Offer) (G : Graph)
    (Q : List DegreeGateCompletionSlot) (P₀ : ℕ→Option (ℕ×Bool)) (x : Edge)
    (P : DegreeGatePlanLabels N s→List ℕ→Edge)
    (S : DegreeGatePlanLabels N s→List ℕ)
    (mark : DegreeGatePlanLabels N s→List ℕ→Finset Offer)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) (t : Offer)
    (hStock : (I,O,t)∈offNativeActualMultiRepeatPaidInventory N s J A Q P₀ x P S mark G)
    (u v : ℕ) (hUV : u≠v)
    (hu : u∈(univ : Finset (Fin (s+2))).image (fun j=>(I j).val))
    (hv : v∈(univ : Finset (Fin (s+2))).image (fun j=>(I j).val))
    (hLive : canonicalEdge u v∈G)
    (hTwo : canonicalEdge u v≠canonicalEdge (degreeAuxFill I x.1) (degreeAuxFill I x.2))
    (hOutside : canonicalEdge u v∉degreeAuxPhysicalMotif
      (degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s)) I) :
    ∃ y : Edge,y.1<y.2 ∧ y.2<s+2 ∧ y≠x ∧
      y∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) ∧
      (I,O,t)∈offNativeActualMultiRepeatTwoChordInventory N s J A Q P₀ x y P S mark G := by
  classical
  unfold offNativeActualMultiRepeatPaidInventory at hStock
  obtain ⟨I',hI,hO⟩ := mem_biUnion.mp hStock
  obtain ⟨O',hO',ht⟩ := mem_biUnion.mp hO
  obtain ⟨t',ht',he⟩ := mem_image.mp ht
  cases he
  obtain ⟨y,hy,hyN,hNe,hyNot,hPaid⟩ := off_native_actual_paid_second_chord P₀ G I x u v hUV
    hI hu hv hLive hTwo hOutside
  refine ⟨y,hy,hyN,hNe,hyNot,?_⟩
  exact mem_biUnion.mpr ⟨I,hPaid,mem_biUnion.mpr ⟨O,hO',mem_image.mpr ⟨t,ht',rfl⟩⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
