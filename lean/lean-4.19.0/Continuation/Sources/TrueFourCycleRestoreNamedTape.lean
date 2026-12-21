module

public import TrueFourCycleRestoreNativeTapeCoupling
public import TrueFourCycleEffectiveHeterogeneousMarginal
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

def restoreExternalOfferEmb {os : List Offer} (off : Offer→Bool) :
    OfferType (restoreExterior off os) ↪ OfferType os :=
  ⟨fun T=>⟨T.val,List.mem_toFinset.mpr ((restore_mem_exterior off os T.val).mp
      (List.mem_toFinset.mp T.property)).1⟩,
    fun _ _ h=>Subtype.ext (congrArg (fun T : OfferType os => T.val) h)⟩

/-- Every selected named gate is a genuine initially eligible suffix
    offer and belongs to no coordinate in the exterior array. -/
def restoreSelectedMasterEmb {N : Type*} {os : List Offer} (off : Offer→Bool)
    (gate : N ↪ OfferType os) (hG : ∀ i,off (gate i).val=true) :
    N ⊕ OfferType (restoreExterior off os) ↪ OfferType os where
  toFun := Sum.elim gate (restoreExternalOfferEmb off)
  inj' := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (gate.injective h)
      | inr T =>
        have hOff := (restore_mem_exterior off os T.val).mp (List.mem_toFinset.mp T.property)
        have hEq : (gate i).val=T.val := congrArg Subtype.val h
        rw [←hEq,hG i] at hOff
        cases hOff.2
    | inr T =>
      cases b with
      | inl j =>
        have hOff := (restore_mem_exterior off os T.val).mp (List.mem_toFinset.mp T.property)
        have hEq : T.val=(gate j).val := congrArg Subtype.val h
        rw [hEq,hG j] at hOff
        cases hOff.2
      | inr U => exact congrArg Sum.inr ((restoreExternalOfferEmb off).injective h)

/-- Conditioning on named gate *values* is ordinary product Fubini:
    no named mark is read by the exterior first-read decoder. No
    independence is claimed after restricting to the clean event. -/
theorem restore_named_gate_external_clocks_preserve
    {N : Type*} [Fintype N] {os : List Offer}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (off : Offer→Bool) (gate : N ↪ OfferType os) (hG : ∀ i,off (gate i).val=true) :
    MeasurePreserving
      (fun x : OfferType os→ℝ=>(fun i=>x (gate i),fun U=>x (restoreExternalOfferEmb off U)))
      (Measure.pi (fun _ : OfferType os=>μ))
      ((Measure.pi (fun _ : N=>μ)).prod (Measure.pi (fun _ : OfferType (restoreExterior off os)=>μ))) := by
  have hM := effective_heterogeneous_clock_marginal (fun _ : OfferType os=>μ)
    (restoreSelectedMasterEmb off gate hG)
  have hSplit := measurePreserving_sumPiEquivProdPi
    (fun _ : N ⊕ OfferType (restoreExterior off os)=>μ)
  exact hSplit.comp hM

/-- Add untouched mark coordinates to the global measure-preserving
    decoder; every clean point continues to have exact pin matching. -/
theorem restore_decoder_preserves_named_product {N I : Type*} [Fintype N] [Fintype I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (D : (I→ℝ)→(I→ℝ))
    (hD : MeasurePreserving D (Measure.pi (fun _ : I=>μ)) (Measure.pi (fun _ : I=>μ))) :
    MeasurePreserving (fun x : (N→ℝ)×(I→ℝ)=>(x.1,D x.2))
      ((Measure.pi (fun _ : N=>μ)).prod (Measure.pi (fun _ : I=>μ)))
      ((Measure.pi (fun _ : N=>μ)).prod (Measure.pi (fun _ : I=>μ))) :=
  (MeasurePreserving.id _).prod hD

end
end JSP960.TrueFourCycle
