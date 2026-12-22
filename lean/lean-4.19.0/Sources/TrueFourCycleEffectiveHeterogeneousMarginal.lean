module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

/-- Restriction to occupied physical port labels preserves the product
law even though different private lifetime marginals need not agree. -/
theorem effective_heterogeneous_clock_marginal {O I : Type*} [Fintype O] [Fintype I]
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] (e : O↪I) :
    MeasurePreserving (fun x : I→ℝ=>fun o=>x (e o))
      (Measure.pi μ) (Measure.pi fun o=>μ (e o)) := by
  have hM : Measurable (fun (x : I → ℝ) (o : O) => x (e o)) :=
    Measurable.of_eval (fun o => measurable_pi_apply (e o))
  refine ⟨hM,?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  rw [Measure.map_apply hM (MeasurableSet.univ_pi hS)]
  classical
  let A := {i : I // i ∈ Set.range e}
  let : Fintype A := Subtype.fintype _
  let e' : O ≃ A := Equiv.ofInjective (⇑e) e.injective
  let B := {i : I // i ∉ Set.range e}
  let : Fintype B := Subtype.fintype _
  let b := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : I => ℝ) (fun i => i ∈ Set.range e)
  let c := MeasurableEquiv.piCongrLeft (fun _ : O => ℝ) e'.symm
  let OBox : Set (O → ℝ) := Set.univ.pi S
  have hBox : MeasurableSet OBox := MeasurableSet.univ_pi hS
  have hn := measurePreserving_piEquivPiSubtypeProd μ (fun i => i ∈ Set.range e)
  have hC := measurePreserving_piCongrLeft (fun o : O => μ (e o)) e'.symm
  have hCsrc : (fun a : A=>μ (e (e'.symm a)))=(fun a : A=>μ a.1) := by
    funext a
    have hh : e' (e'.symm a)=a := e'.apply_symm_apply a
    exact congrArg (fun x : A=>μ x.1) hh
  rw [hCsrc] at hC
  have hEq : (fun (x : I → ℝ) (o : O) => x (e o)) ⁻¹' OBox =
      b ⁻¹' ((c ⁻¹' OBox) ×ˢ (Set.univ : Set (B → ℝ))) := by
    ext x
    simp only [b,c,MeasurableEquiv.piEquivPiSubtypeProd_apply,
      Set.mem_preimage,Set.mem_prod,Set.mem_univ,and_true]
    have hh : c (fun i => x i.val) = (fun o => x (e o)) := by
      funext o
      change (Equiv.piCongrLeft (fun _ : O => ℝ) e'.symm) (fun i => x i.val) o = x (e o)
      have h := Equiv.piCongrLeft_apply_apply (fun _ : O => ℝ) e'.symm
        (fun i => x i.val) (e' o)
      rw [e'.symm_apply_apply] at h
      exact h
    rw [hh]
  rw [show Set.univ.pi S = OBox by rfl, hEq]
  calc
    _ = ((Measure.pi fun a : A => μ a.1).prod
        (Measure.pi fun b : B => μ b.1)) ((c ⁻¹' OBox) ×ˢ Set.univ) :=
      hn.measure_preimage ((hBox.preimage c.measurable).prod
        MeasurableSet.univ).nullMeasurableSet
    _ = (Measure.pi fun a : A => μ a.1) (c ⁻¹' OBox) := by
      rw [Measure.prod_prod,measure_univ,mul_one]
    _ = (Measure.pi fun o : O => μ (e o)) OBox := hC.measure_preimage hBox.nullMeasurableSet
    _ = _ := Measure.pi_pi _ _

#print axioms effective_heterogeneous_clock_marginal
end
end JSP960.TrueFourCycle
