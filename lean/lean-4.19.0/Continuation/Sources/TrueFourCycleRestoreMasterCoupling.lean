module

public import TrueFourCycleRestoreMasterChart
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival.FirstRead JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival
open scoped Classical
noncomputable section

variable {A : Type*} [Fintype A]

abbrev RestoreMaster (A : Type*) (off : Offer→Bool) (os : List Offer) :=
  (RestoreNamed off os→ℝ) × Tape A (OfferType (restoreExterior off os)) ℝ

def restoreMasterLaw (A : Type*) [Fintype A] (off : Offer→Bool) (os : List Offer)
    (μ : Measure ℝ) : Measure (RestoreMaster A off os) :=
  (Measure.pi fun _ : RestoreNamed off os=>μ).prod (PriorityClockLaw.clockMeasure μ)

def restoreMasterPhysical {off : Offer→Bool} {os : List Offer} (z : RestoreMaster A off os) :
    OfferType os→ℝ :=
  Sum.elim z.1 (fun e=>z.2 (.inr e)) ∘ (restoreLiteralSplit off os).symm

def restoreMasterExterior {off : Offer→Bool} {os : List Offer} (z : RestoreMaster A off os) :
    OfferType (restoreExterior off os)×Fin 1→ℝ := fun i=>z.2 (.inr i.1)

omit [Fintype A] in
theorem restore_master_physical_off {off : Offer→Bool} {os : List Offer}
    (z : RestoreMaster A off os) (T : OfferType (restoreExterior off os)) :
    restoreMasterPhysical z (restoreExternalOfferEmb off T)=z.2 (.inr T) := by
  unfold restoreMasterPhysical
  rw [←restore_literal_split_on_exterior off os T,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem restore_master_reproduction {off : Offer→Bool} {os : List Offer}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (restoreMasterPhysical (A:=A) (off:=off) (os:=os))
      (restoreMasterLaw A off os μ) (PriorityClockLaw.clockMeasure μ) := by
  let I := RestoreNamed off os
  let K := OfferType (restoreExterior off os)
  let emb : K ↪ A⊕K := ⟨Sum.inr,Sum.inr_injective⟩
  have hPr := effective_heterogeneous_clock_marginal (fun _ : A⊕K=>μ) emb
  have hP : MeasurePreserving (fun z : RestoreMaster A off os=>(z.1,fun T : K=>z.2 (.inr T)))
      (restoreMasterLaw A off os μ) ((Measure.pi fun _ : I=>μ).prod (Measure.pi fun _ : K=>μ)) :=
    (MeasurePreserving.id _).prod hPr
  have hUn := (measurePreserving_sumPiEquivProdPi (fun _ : I⊕K=>μ)).symm
  exact (restore_literal_split_full_measure off os μ).comp (hUn.comp hP)

theorem restore_master_one_bank {off : Offer→Bool} {os : List Offer}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (restoreMasterExterior (A:=A) (off:=off) (os:=os))
      (restoreMasterLaw A off os μ) (PriorityClockLaw.clockMeasure μ) := by
  let K := OfferType (restoreExterior off os)
  let emb : K×Fin 1 ↪ A⊕K :=
    (restoreOneBankEquiv K).toEmbedding.trans ⟨Sum.inr,Sum.inr_injective⟩
  have hM := effective_heterogeneous_clock_marginal (fun _ : A⊕K=>μ) emb
  have hS : MeasurePreserving (Prod.snd : RestoreMaster A off os→Tape A K ℝ)
      (restoreMasterLaw A off os μ) (PriorityClockLaw.clockMeasure μ) := by
    unfold restoreMasterLaw PriorityClockLaw.clockMeasure
    exact ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact hM.comp hS

theorem restore_master_decoded_named_and_private {off : Offer→Bool} {os : List Offer}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : Tape A (OfferType (restoreExterior off os)) ℝ→Tape A (OfferType (restoreExterior off os)) ℝ)
    (hF : MeasurePreserving F (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ)) :
    MeasurePreserving (fun z : RestoreMaster A off os=>(z.1,fun a : A=>F z.2 (.inl a)))
      (restoreMasterLaw A off os μ)
      ((Measure.pi fun _ : RestoreNamed off os=>μ).prod (Measure.pi fun _ : A=>μ)) := by
  let K := OfferType (restoreExterior off os)
  let e : A ↪ A⊕K := ⟨Sum.inl,Sum.inl_injective⟩
  unfold PriorityClockLaw.clockMeasure at hF
  unfold restoreMasterLaw PriorityClockLaw.clockMeasure
  exact (MeasurePreserving.id _).prod
    ((effective_heterogeneous_clock_marginal (fun _ : A⊕K=>μ) e).comp hF)

end
end JSP960.TrueFourCycle
