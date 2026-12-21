module

public import SATReverseDecisionTail
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

theorem peak.join_trial (n : ℕ) (x y : UnitInterval) (R : Bool → ProbabilityMeasure A)
    {v : ℝ} (h : peak n (soup (SAT.mult x y) R) (selected (SAT.mult x y) R) v) :
    IsGreatest (rewards (join R) n x y) v := by
  constructor
  · obtain ⟨a,ha,hv⟩ := h.1
    exact ⟨a,ha,(trial_join n x y R ha).trans hv⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (trial_join n x y R ha).trans_le (h.2 ⟨a,ha,rfl⟩)

theorem peak.parallel_trial (n : ℕ) (x y : UnitInterval) (R : Bool → ProbabilityMeasure A)
    (S : Bool → ProbabilityMeasure B) {v : ℝ}
    (h : peak n ((soup x R).prod (soup y S)) ((selected x R).prod (selected y S)) v) :
    IsGreatest (rewards (parallel R S) n x y) v := by
  constructor
  · obtain ⟨a,ha,hv⟩ := h.1
    exact ⟨a,ha,(trial_parallel n x y R S ha).trans hv⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (trial_parallel n x y R S ha).trans_le (h.2 ⟨a,ha,rfl⟩)

def scoreTop (n : ℕ) (x y : UnitInterval) (R : Bool → Bool → Measure A) :=
  sSup (rewards R n x y)

variable (R : Bool → Bool → Measure A) [∀ i j, IsProbabilityMeasure (R i j)]

theorem trial_le (n : ℕ) (x y : UnitInterval) {a : A→UnitInterval} (ha : Measurable a) :
    trial n x y R a ≤ scoreTop n x y R := by
  refine le_csSup ?_ ⟨a,ha,rfl⟩
  refine ⟨(n:ℝ)+1,?_⟩
  rintro _ ⟨b,_,rfl⟩
  exact (le_abs_self _).trans (trial_abs R n x y b)

omit [∀ i j, IsProbabilityMeasure (R i j)] in
theorem scoreTop_le {n : ℕ} {x y : UnitInterval} {v : ℝ}
    (h : ∀ a : A→UnitInterval, Measurable a → trial n x y R a ≤ v) :
    scoreTop n x y R ≤ v := by
  refine csSup_le ⟨_,fun _=>⟨0,le_rfl,zero_le_one⟩,measurable_const,rfl⟩ ?_
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

theorem scoreTop_abs (n : ℕ) (x y : UnitInterval) :
    |scoreTop n x y R| ≤ (n:ℝ)+1 := by
  let a := fun _ : A=> (⟨0,le_rfl,zero_le_one⟩ : UnitInterval)
  refine abs_le.mpr ⟨(abs_le.mp (trial_abs R n x y a)).1.trans (trial_le R n x y
    (show Measurable a from measurable_const)),scoreTop_le R fun b _=>?_⟩
  exact (abs_le.mp (trial_abs R n x y b)).2

theorem scoreTop_gap (n : ℕ) (x y x' y' : UnitInterval) :
    |scoreTop n x y R-scoreTop n x' y' R| ≤ 2*((n:ℝ)+1)*(|x.val-x'.val|+|y.val-y'.val|) := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (scoreTop_le R fun a ha=>?_),
    sub_le_iff_le_add.mpr (scoreTop_le R fun a ha=>?_)⟩
  · exact (sub_le_iff_le_add.mp (abs_le.mp (trial_gap R n x y x' y' a)).2).trans
      (add_le_add le_rfl (trial_le R n x' y' ha))
  · have h := (abs_le.mp (trial_gap R n x y x' y' a)).1
    exact (sub_le_iff_le_add.mp (by linarith only [h] :
        trial n x' y' R a-trial n x y R a ≤ 2*((n:ℝ)+1)*(|x.val-x'.val|+|y.val-y'.val|))).trans
      (add_le_add le_rfl (trial_le R n x y ha))

#print axioms scoreTop_gap
end Response.SATModel.ReverseReport.Cavity
