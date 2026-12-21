module

public import TrueFourCycleNativeGenericFreshBank
public import TrueFourCycleHigherOffReplicaIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators Classical
noncomputable section

def higherOffReplicaBankKey (O : Type*) (s : ℕ) :
    (O ⊕ (Σ _ : Fin s, O)) ↪ (O × Fin (s+1)) where
  toFun
    | .inl o => (o,0)
    | .inr ⟨i,o⟩ => (o,i.succ)
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (congrArg Prod.fst h)
      | inr b =>
        have hz := congrArg (fun p : O × Fin (s+1)=>p.2.val) h
        simp at hz
    | inr a =>
      cases b with
      | inl b =>
        have hz := congrArg (fun p : O × Fin (s+1)=>p.2.val) h
        simp at hz
      | inr b =>
        obtain ⟨i,o⟩ := a
        obtain ⟨j,p⟩ := b
        have hI : i=j := Fin.succ_injective _ (congrArg Prod.snd h)
        have hX : o=p := congrArg Prod.fst h
        subst j
        subst p
        rfl

def higherOffTypedBank {O : Type*} {s : ℕ} (z : O × Fin (s+1)→ℝ) :
    (O→ℝ)×(Fin s→O→ℝ) :=
  (fun o=>z (o,0),fun i o=>z (o,i.succ))

theorem higher_off_typed_bank_preserves {O : Type*} [Fintype O] (s : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (higherOffTypedBank (O:=O) (s:=s)) (PriorityClockLaw.clockMeasure μ)
      ((PriorityClockLaw.clockMeasure μ : Measure (O→ℝ)).prod
        (Measure.pi (fun _ : Fin s=>(PriorityClockLaw.clockMeasure μ : Measure (O→ℝ))))) := by
  exact exact_pinned_and_unequal_side_bank_product μ (higherOffReplicaBankKey O s)

theorem higher_off_typed_replica_centered_integral {O : Type*} [Fintype O] (s : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Fin s→(O→ℝ)→ℝ)
    (hMeas : ∀ i,Measurable (A i))
    (hA : ∀ i,Integrable (A i) (PriorityClockLaw.clockMeasure μ))
    (hJ : Integrable (fun z : (O→ℝ)×(Fin s→O→ℝ)=>∏ i,(A i z.1-A i (z.2 i)))
      ((PriorityClockLaw.clockMeasure μ : Measure (O→ℝ)).prod
        (Measure.pi (fun _ : Fin s=>(PriorityClockLaw.clockMeasure μ : Measure (O→ℝ)))))) :
    (∫ z : O×Fin (s+1)→ℝ,
      (∏ i,(A i (fun o=>z (o,0))-A i (fun o=>z (o,i.succ))))
        ∂(PriorityClockLaw.clockMeasure μ)) =
    ∫ x : O→ℝ,(∏ i,(A i x-(∫ y,A i y ∂(PriorityClockLaw.clockMeasure μ))))
      ∂(PriorityClockLaw.clockMeasure μ) := by
  let ν : Measure (O→ℝ) := PriorityClockLaw.clockMeasure μ
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  let G := fun z : (O→ℝ)×(Fin s→O→ℝ) => ∏ i,(A i z.1-A i (z.2 i))
  have hG : Measurable G := by
    unfold G
    exact Finset.measurable_prod _ (fun i _ =>
      ((hMeas i).comp measurable_fst).sub
        ((hMeas i).comp ((measurable_pi_apply i).comp measurable_snd)))
  have hB := higher_off_typed_bank_preserves (O:=O) s μ
  change (∫ z,G (higherOffTypedBank z) ∂(PriorityClockLaw.clockMeasure μ))=_
  calc
    _ = ∫ z,G z ∂(Measure.map higherOffTypedBank (PriorityClockLaw.clockMeasure μ)) :=
      (integral_map_of_stronglyMeasurable hB.measurable hG.stronglyMeasurable).symm
    _ = _ := by
      rw [hB.map_eq]
      exact higher_off_centered_whole_replica_identity ν A hA hJ

theorem higher_off_bounded_typed_replica_integral {O : Type*} [Fintype O] (s : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Fin s→(O→ℝ)→ℝ)
    (hMeas : ∀ i,Measurable (A i)) (h01 : ∀ i x,0≤A i x ∧ A i x≤1) :
    (∫ z : O×Fin (s+1)→ℝ,
      (∏ i,(A i (fun o=>z (o,0))-A i (fun o=>z (o,i.succ))))
        ∂(PriorityClockLaw.clockMeasure μ)) =
    ∫ x : O→ℝ,(∏ i,(A i x-(∫ y,A i y ∂(PriorityClockLaw.clockMeasure μ))))
      ∂(PriorityClockLaw.clockMeasure μ) := by
  let ν : Measure (O→ℝ) := PriorityClockLaw.clockMeasure μ
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  apply higher_off_typed_replica_centered_integral s μ A hMeas
  · intro i
    apply (integrable_const (1:ℝ)).mono' (hMeas i).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (h01 i x).1] using (h01 i x).2)
  · let G := fun z : (O→ℝ)×(Fin s→O→ℝ)=>∏ i,(A i z.1-A i (z.2 i))
    have hG : Measurable G := by
      unfold G
      exact Finset.measurable_prod _ (fun i _ =>
        ((hMeas i).comp measurable_fst).sub
          ((hMeas i).comp ((measurable_pi_apply i).comp measurable_snd)))
    apply (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z=>by
      rw [Real.norm_eq_abs]
      unfold G
      rw [Finset.abs_prod]
      have h01Bound (i : Fin s) : |A i z.1-A i (z.2 i)|≤(1:ℝ) :=
        abs_le.mpr ⟨by linarith [(h01 i z.1).1,(h01 i (z.2 i)).2],
          by linarith [(h01 i z.1).2,(h01 i (z.2 i)).1]⟩
      simpa using Finset.prod_le_prod (s:=Finset.univ)
        (g:=fun _ : Fin s=>(1:ℝ)) (fun _ _=>abs_nonneg _) (fun i _=>h01Bound i))

#print axioms higher_off_bounded_typed_replica_integral
#print axioms higher_off_typed_bank_preserves
#print axioms higher_off_typed_replica_centered_integral
end
end JSP960.TrueFourCycle
