module

public import TrueFourCycleNativeChamberDensityVolume
@[expose] public section

/-! Final scalar price of a fixed stopped cell with mixed named
and private marks. The actual fresh rows may pay old clocks;
only the product of both payments must dominate the Q² chamber
weight for each retained coordinate. -/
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
theorem actual_named_and_private_paid_cell_factorial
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
    ∀ (u₀ freshOld : (P₀→ℝ)→ℝ≥0∞),Measurable u₀→Measurable freshOld→
    Measure.map oldPin θ≤(Measure.pi (fun _ : P₀=>clockMeasure)).withDensity u₀ →
    (∀ x,u₀ x*freshOld x≤w x) →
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
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro L N P₀ P₁ split S θ chamber w v oldPin hPin u₀ freshOld hU₀ hFO hOld hOnce horizon hHor hProduct pin E
  have hC : MeasurableSet chamber := by
    have hs : MeasurableSet {x : Fin m→ℝ | StrictMono x} := by
      simp only [StrictMono,ofPred_forall]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases h : i < j
      · simpa [h] using measurableSet_lt
          (measurable_pi_apply i : Measurable (fun x : Fin m→ℝ=>x i)) (measurable_pi_apply j)
      · simp [h]
    have hBox : MeasurableSet {x : Fin m→ℝ | ∀ j,x j∈Icc (0:ℝ) 1} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter (fun j=>measurable_pi_apply j measurableSet_Icc)
    exact S.symm.measurable (hs.inter hBox)
  let allowed : Set (L×(P₁→ℝ)) := (fun z=>(oldPin z.1,z.2))⁻¹'chamber
  have hA : MeasurableSet allowed := hC.preimage ((hPin.comp measurable_fst).prodMk measurable_snd)
  let μO := Measure.pi (fun _ : P₀=>clockMeasure)
  let μN := Measure.pi (fun _ : P₁=>clockMeasure)
  have hW : Measurable w :=
    measurable_const.mul (Finset.measurable_prod _ (fun j _=>(weightENN_measurable D).comp (measurable_pi_apply j)))
  have hKernel := actual_stopped_scope_named_fresh_kernel G hG read accept a fuel hCap key allowed hA horizon hHor
  change (Measure.map split ((PriorityClockLaw.clockMeasure clockMeasure).restrict
    (stoppedScopeCell G read accept))) E = _ at hKernel
  rw [hKernel]
  refine (old_pin_density_combines_with_fresh_payment_at_old_pins θ μO μN oldPin hPin u₀ freshOld w
    hU₀ hFO hW v hOld hOnce chamber hC _ ?_).trans ?_
  · intro y
    have hV : Measurable v := by
      apply measurable_const.mul
      apply Finset.measurable_prod
      intro j _
      by_cases h : j.val∈new
      · simpa only [h,ite_true,Function.comp_def] using (weightENN_measurable D).comp (measurable_pi_apply j)
      · simp [h]
    rw [←lintegral_const_mul _ hV]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=μN) ((measurable_const.prodMk measurable_id) hC :
      MeasurableSet (Prod.mk (oldPin y) ⁻¹'chamber))] with t ht
    exact hProduct y t ht
  · exact normalized_old_and_fresh_clock_chamber_volume old new hDis D hD β₀ β₁

end
end JSP960.TrueFourCycle

