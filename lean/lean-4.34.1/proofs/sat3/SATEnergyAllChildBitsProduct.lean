module

public import SATEnergyAssembledWindowMeasure
public import SATEnergyActualMarkedEdgeRoot
public import Mathlib.Probability.ConditionalProbability
@[expose] public section

/-! Given the full bare child environments, local legality is a test of
the vector of warning bits only. Once the **entire** vector is disclosed,
conditioning on selection leaves an independent product of the actual
child laws restricted to those bits, at arbitrary finite degree. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Set
namespace Response.SATModel.EnergyBridge

theorem finite_product_inv_finite {I : Type} (u : I→ℝ≥0∞) (s : Finset I) (hu : ∀ i,u i≠∞) :
    (∏ i∈s,u i)⁻¹ = ∏ i∈s,(u i)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,ENNReal.mul_inv,ih]
      · exact Or.inr (ENNReal.prod_ne_top (fun j _ => hu j))
      · exact Or.inl (hu i)

theorem cond_pi_rect {I : Type} [Fintype I] {Y : I→Type} [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (Y i)) [∀ i,IsFiniteMeasure (μ i)]
    (C : ∀ i,Set (Y i)) (hC : ∀ i,MeasurableSet (C i)) :
    cond (Measure.pi μ) (Set.univ.pi C) = Measure.pi (fun i => cond (μ i) (C i)) := by
  apply (Measure.pi_eq (μ:=fun i=>cond (μ i) (C i)) ?_).symm
  intro A hA
  rw [cond_apply (MeasurableSet.univ_pi hC),← Set.pi_inter_distrib,Measure.pi_pi,Measure.pi_pi,
    finite_product_inv_finite _ _ (fun i=>measure_ne_top (μ i) (C i)),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (cond_apply (hC i) (μ i) (A i)).symm

theorem cond_selected_pi_rect {I : Type} [Fintype I] {Y : I→Type} [∀ i,MeasurableSpace (Y i)]
    (μ : ∀ i,Measure (Y i)) [∀ i,IsFiniteMeasure (μ i)]
    (C : ∀ i,Set (Y i)) (hC : ∀ i,MeasurableSet (C i)) (K : Set (∀ i,Y i)) (hK : MeasurableSet K)
    (hsub : Set.univ.pi C⊆K) :
    cond (cond (Measure.pi μ) K) (Set.univ.pi C) = Measure.pi (fun i=>cond (μ i) (C i)) := by
  rw [cond_cond_eq_cond_inter hK (MeasurableSet.univ_pi hC),Set.inter_eq_right.mpr hsub,cond_pi_rect μ C hC]

def allChildWarningBits (p : WholeHalf) (r : ChildHistoryFamily p) : PhysicalChildIndex p→Bool :=
  fun c=>rootWarning (r c)

theorem childRootBitCylinder (p : WholeHalf) (b : PhysicalChildIndex p→Bool) :
    Set.univ.pi (fun c : PhysicalChildIndex p => variableBitEvent (b c)) =
      allChildWarningBits p ⁻¹' {b} := by
  ext r
  change _ ↔ allChildWarningBits p r=b
  simp [allChildWarningBits,variableBitEvent,funext_iff]

theorem rawChildHistories_after_all_bits (p : WholeHalf) (b : PhysicalChildIndex p→Bool)
    (K : Set (ChildHistoryFamily p)) (hK : MeasurableSet K)
    (hsub : allChildWarningBits p ⁻¹' {b} ⊆ K) :
    cond (cond (rawChildHistories p) K) (allChildWarningBits p ⁻¹' {b}) =
      Measure.pi (fun c : PhysicalChildIndex p =>
        cond (halfFullKernel (indexedPhysicalHalf p c)) (variableBitEvent (b c))) := by
  rw [← childRootBitCylinder] at hsub ⊢
  exact cond_selected_pi_rect _ _ (fun c=>variableBitEvent_measurable (b c)) K hK hsub

def childBitArmSafe (p : WholeHalf) (b : PhysicalChildIndex p→Bool) (s : Bool) : Prop :=
  ∀ j : Fin (actualArm p s).1, ¬(b ⟨s,j,false⟩=true ∧ b ⟨s,j,true⟩=true)

theorem keptChildHistoriesBits (p : WholeHalf) (r : ChildHistoryFamily p) :
    r∈keptChildHistories p ↔
      childBitArmSafe p (allChildWarningBits p r) true ∨ childBitArmSafe p (allChildWarningBits p r) false := by
  change rootArmCodesSafe p true (childCodesAt p 0 r) ∨ rootArmCodesSafe p false (childCodesAt p 0 r) ↔ _
  simp [rootArmCodesSafe,childBitArmSafe,allChildWarningBits,childCodesAt,finiteWarningRead,rootWarning,warningRead]

theorem true_legal_children_factor_after_bits (p : WholeHalf) (b : PhysicalChildIndex p→Bool)
    (hb : childBitArmSafe p b true ∨ childBitArmSafe p b false) :
    cond (cond (rawChildHistories p) (keptChildHistories p)) (allChildWarningBits p ⁻¹' {b}) =
      Measure.pi (fun c : PhysicalChildIndex p =>
        cond (halfFullKernel (indexedPhysicalHalf p c)) (variableBitEvent (b c))) := by
  apply rawChildHistories_after_all_bits p b _ (keptChildHistories_measurable p)
  intro r hr
  have he : allChildWarningBits p r=b := hr
  rw [keptChildHistoriesBits,he]
  exact hb

#print axioms true_legal_children_factor_after_bits
#print axioms cond_selected_pi_rect
#print axioms rawChildHistories_after_all_bits
end Response.SATModel.EnergyBridge
