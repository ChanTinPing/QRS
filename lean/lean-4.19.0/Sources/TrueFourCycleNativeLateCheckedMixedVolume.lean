module

public import TrueFourCycleNativeNamedActualPayment
public import TrueFourCycleNativeLateCheckedDensity
@[expose] public section

/-! A stopped old-clock density that is only sharp on the unit box
is sufficient for the actual mixed-cell payment. Outside the box
the same joint chamber cannot occur, so the fresh multiplier is
set to exactly zero (including when the old density is infinite).
This is the emitted shape of the actual checked old density. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R I O Ans : Type*} [Fintype R] [Fintype I] [Fintype O] [DecidableEq O] [Countable Ans]
variable {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (a : Address R g os B) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

set_option maxHeartbeats 3100000 in
theorem actual_named_and_private_paid_cell_factorial_with_unit_box_old_density
    {m : ℕ} (old new : Finset (Fin m)) (hDis : Disjoint old new)
    (D : ℝ) (hD : 0<D) (β₀ β₁ : ℝ≥0∞)
    (G : Program O ℝ Ans)
    (hG : MeasurableFibers (G.run : (O→ℝ)→List O×Ans))
    (read : Finset O) (accept : List O×Ans→Prop)
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (key : {j : Fin m // j∉old}⊕(Σ i,{q // q∈Cone (a i)})↪{o : O // o∉read}) :
    let L := {o : O // o∈read}→ℝ
    let N := {o : O // o∉read}→ℝ
    let P₀ := {j : Fin m // j∈old}
    let P₁ := {j : Fin m // j∉old}
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
    let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m=>ℝ) (fun j=>j∈old)
    let θ := (Measure.pi (fun _ : {o : O // o∈read}=>clockMeasure)).restrict
      (stoppedScopeLocal G read accept)
    let chamber := {z : (P₀→ℝ)×(P₁→ℝ) | StrictMono (S.symm z) ∧
      ∀ j,S.symm z j∈Icc (0:ℝ) 1}
    let w (u : P₀→ℝ) := β₀*∏ j : P₀,weightENN D (u j)
    let v (t : P₁→ℝ) := β₁*∏ j : P₁,if j.val∈new then weightENN D (t j) else 1
    ∀ (oldPin : L→(P₀→ℝ)),Measurable oldPin→
    let box := {x : P₀→ℝ | ∀ j,x j∈Icc (0:ℝ) 1}
    ∀ (u₀ freshOld : (P₀→ℝ)→ℝ≥0∞),Measurable u₀→Measurable freshOld→
    Measure.map oldPin θ≤(Measure.pi (fun _ : P₀=>clockMeasure)).withDensity
      (fun x=>if x∈box then u₀ x else ⊤) →
    (∀ x∈box,u₀ x*freshOld x≤w x) →
    ∀ (horizon : (L×(P₁→ℝ))→I→ℝ),(∀ i,Measurable (fun t=>horizon t i)) →
    (∀ y t,(oldPin y,t)∈chamber →
      (∏ i,failMass (a i) (fuel i) (horizon (y,t) i))≤freshOld (oldPin y)*v t) →
    let pin (z : L×N) (p : P₁) := z.2 (key (.inl p))
    let E := {z : L×N | (oldPin z.1,pin z)∈chamber ∧
      ∀ i,(fun w : {q // q∈Cone (a i)}=>z.2 (key (.inr ⟨i,w⟩)))∈
        freshCandidateConeMass (a i) (fuel i) (horizon (z.1,pin z) i)}
    Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict
      (stoppedScopeCell G read accept)) E ≤
      (β₀*β₁*(ENNReal.ofReal (1+2*D))^((Finset.univ \ (old∪new)).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  intro L N P₀ P₁ split S θ chamber w v oldPin hPin box u₀ freshOld hu₀ hFresh hOld hDom horizon hHor hProd pin E
  let u := fun x=>if x∈box then u₀ x else ⊤
  let f := fun x=>if x∈box then freshOld x else 0
  have hBox : MeasurableSet box := by
    change MeasurableSet {x : P₀→ℝ | ∀ j,x j∈Icc (0:ℝ) 1}
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun j=>measurable_pi_apply j measurableSet_Icc)
  have hu : Measurable u := hu₀.ite hBox measurable_const
  have hf : Measurable f := hFresh.ite hBox measurable_const
  have hUF (x : P₀→ℝ) : u x*f x≤w x := by
    by_cases h : x∈box
    · simpa only [u,f,h,ite_true] using hDom x h
    · simp [u,f,h]
  have hBoxOf (y : L) (t : P₁→ℝ) (ht : (oldPin y,t)∈chamber) : oldPin y∈box := by
    intro j
    have h := ht.2 j.val
    change S.symm (oldPin y,t) j.val∈Icc (0:ℝ) 1 at h
    simpa [S,MeasurableEquiv.piEquivPiSubtypeProd,j.property] using h
  exact actual_named_and_private_paid_cell_factorial old new hDis D hD β₀ β₁ G hG read accept a fuel hCap
    key oldPin hPin u f hu hf hOld hUF horizon hHor (fun y t ht=>by
      simpa only [f,ite_eq_left (hBoxOf y t ht)] using hProd y t ht)

end
end JSP960.TrueFourCycle

