module

public import TrueFourCycleRestoreRankChamber
public import TrueFourCycleRestoreTapeBad
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

abbrev RestoreNamed (off : Offer→Bool) (os : List Offer) :=
  {T : OfferType os // off T.val=true}

def restoreLiteralSplit (off : Offer→Bool) (os : List Offer) :
    RestoreNamed off os ⊕ OfferType (restoreExterior off os) ≃ OfferType os := by
  let emb : RestoreNamed off os ⊕ OfferType (restoreExterior off os) ↪ OfferType os :=
    restoreSelectedMasterEmb off ⟨Subtype.val,Subtype.val_injective⟩ (fun i=>i.property)
  refine Equiv.ofBijective emb ⟨emb.injective,?_⟩
  intro T
  cases hOff : off T.val
  · let U : OfferType (restoreExterior off os) :=
      ⟨T.val,List.mem_toFinset.mpr ((restore_mem_exterior off os T.val).mpr
        ⟨List.mem_toFinset.mp T.property,hOff⟩)⟩
    exact ⟨.inr U,Subtype.ext rfl⟩
  · exact ⟨.inl ⟨T,hOff⟩,rfl⟩

theorem restore_literal_split_on_exterior (off : Offer→Bool) (os : List Offer)
    (T : OfferType (restoreExterior off os)) :
    restoreLiteralSplit off os (.inr T)=restoreExternalOfferEmb off T := rfl

private theorem restore_coordinate_reindexing {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I → ℝ => fun j : J => x (e.symm j))
      (Measure.pi fun _ : I => μ) (Measure.pi fun _ : J => μ) := by
  have h : (⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e)) =
      (fun x : I → ℝ => fun j : J => x (e.symm j)) := by
    funext x j
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e x (e.symm j)
  rw [←h]
  exact measurePreserving_piCongrLeft (fun _ : J => μ) e

theorem restore_literal_split_full_measure (off : Offer→Bool) (os : List Offer)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let e := restoreLiteralSplit off os
    MeasurePreserving
      (fun f : RestoreNamed off os ⊕ OfferType (restoreExterior off os) → ℝ=>f∘e.symm)
      (Measure.pi (fun _ : RestoreNamed off os ⊕ OfferType (restoreExterior off os)=>μ))
      (Measure.pi (fun _ : OfferType os=>μ)) := by
  intro e
  exact restore_coordinate_reindexing e μ

def restoreOneBankEquiv (I : Type*) : I×Fin 1 ≃ I where
  toFun := Prod.fst
  invFun := fun i=>(i,0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem restore_one_bank_projection (I : Type*) [Fintype I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : I→ℝ=>fun z : I×Fin 1=>x z.1)
      (Measure.pi fun _ : I=>μ) (Measure.pi fun _ : I×Fin 1=>μ) :=
  restore_coordinate_reindexing (restoreOneBankEquiv I).symm μ

theorem restore_one_bank_physical_exterior {os : List Offer}
    (off : Offer→Bool) (x : OfferType os→ℝ)
    (U : OfferType (restoreExterior off os)) :
    let y := fun z : OfferType (restoreExterior off os)×Fin 1=>x (restoreExternalOfferEmb off z.1)
    rawReplicaPriority (restoreExterior off os) y (fun _=>0) U.val=physicalTapeExtend os x U.val := by
  intro y
  change _ = physicalTapeExtend os x (restoreExternalOfferEmb off U).val
  rw [physicalTapeExtend_apply]
  simp only [rawReplicaPriority,dite_eq_left U.property,y]

end
end JSP960.TrueFourCycle
