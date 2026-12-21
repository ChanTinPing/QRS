module

public import SATReverseDecisionLottery
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {X T A : Type} [MeasurableSpace X] [MeasurableSpace A]
  [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem fibre_pay {μ : Measure X} {f : X→ℝ} (hf : Integrable f μ)
    {t : X→T} (ht : Measurable t) :
    HasSum (fun y=>∫ x, if t x = y then f x else 0 ∂μ) (∫ x,f x ∂μ) := by
  let s := fun y=>t ⁻¹' {y}
  have hu : (⋃ y,s y) = univ := Set.eq_univ_of_forall fun x=>mem_iUnion.mpr ⟨t x,rfl⟩
  have hs := hasSum_integral_iUnion (s:=s) (fun y=>ht (measurableSet_singleton y))
    (fun _ _ h=>Set.disjoint_left.mpr fun _ hx hy=>h (Eq.trans (Eq.symm hx) hy)) (hf.integrableOn)
  rw [hu,setIntegral_univ] at hs
  refine hs.congr_fun fun y=>?_
  rw [←integral_indicator (ht (measurableSet_singleton y))]
  rfl

theorem ticket_partition [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (R : X→Measure A) [∀ x,IsProbabilityMeasure (R x)]
    (n : ℕ) (t : X→T) (b : X→Bool)
    {w : X→ℝ} {C : ℝ} (hw : ∀ x,w x ∈ Icc 0 C)
    {a : T→A→UnitInterval} (ha : ∀ y, Measurable (a y)) :
    HasSum (fun y=>objective n
      (tickets μ R (fun x=>if t x=y then w x else 0))
      (tickets μ R (fun x=>if b x then (if t x=y then w x else 0) else 0)) (a y))
      (∫ x,w x * pay n (b x) (R x) (a (t x)) ∂μ) := by
  have hi : Integrable (fun x=>w x*pay n (b x) (R x) (a (t x))) μ := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (C*((n:ℝ)+1))
      (.of_forall fun x=>?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw x).1]
    exact mul_le_mul (hw x).2 (pay_abs _ _ _ _) (abs_nonneg _) ((hw x).1.trans (hw x).2)
  refine (fibre_pay hi (measurable_of_countable t)).congr_fun fun y=>?_
  have hy (x : X) : (if t x = y then w x else 0) ∈ Icc (0:ℝ) C := by
    split
    · exact hw x
    · exact ⟨le_rfl,(hw x).1.trans (hw x).2⟩
  rw [ticket_objective μ R n b hy (ha y)]
  exact integral_congr_ae (.of_forall fun x=>by
    by_cases h : t x = y
    · simp only [h,ite_true]
    · simp only [ite_eq_right h,zero_mul])

#print axioms ticket_partition
end Response.SATModel.ReverseReport.Cavity
