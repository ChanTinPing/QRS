module

public import SATReverseDecisionProduct
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {A : Type} [MeasurableSpace A]
  (R : Bool → Bool → Measure A) [∀ i j, IsProbabilityMeasure (R i j)]

def rewards (n : ℕ) (x y : UnitInterval) :=
  {v : ℝ | ∃ a : A → UnitInterval, Measurable a ∧ trial n x y R a = v}

theorem trial_abs (n : ℕ) (x y : UnitInterval) (a : A → UnitInterval) :
    |trial n x y R a| ≤ (n:ℝ)+1 :=
  blend_abs _ fun _=>blend_abs _ fun _=>pay_abs _ _ _ _

theorem trial_gap (n : ℕ) (x y x' y' : UnitInterval) (a : A → UnitInterval) :
    |trial n x y R a-trial n x' y' R a| ≤ 2*((n:ℝ)+1)*(|x.val-x'.val|+|y.val-y'.val|) :=
  pairBlend_gap _ _ _ _ (f:=fun i j=>pay n (i && j) (R i j) a) fun _ _=>pay_abs _ _ _ _

theorem near_best (n : ℕ) (x y : UnitInterval) {ε : ℝ} (he : 0 < ε) :
    ∃ a : A → UnitInterval, Measurable a ∧ ∀ b : A → UnitInterval, Measurable b →
      trial n x y R b ≤ trial n x y R a + ε := by
  have hn : (rewards R n x y).Nonempty := ⟨_,fun _=>⟨0,le_rfl,zero_le_one⟩,measurable_const,rfl⟩
  have hu : BddAbove (rewards R n x y) := by
    refine ⟨(n:ℝ)+1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    exact (le_abs_self _).trans (trial_abs R n x y a)
  obtain ⟨_,⟨a,ha,rfl⟩,hs⟩ := exists_lt_of_lt_csSup hn (sub_lt_self _ he)
  exact ⟨a,ha,fun b hb=>(le_csSup hu (show trial n x y R b ∈ rewards R n x y from
    ⟨b,hb,rfl⟩)).trans (sub_lt_iff_lt_add.mp hs).le⟩

theorem near_best_error (n : ℕ) (x y x' y' : UnitInterval) {ε v : ℝ}
    (h : IsGreatest (rewards R n x y) v)
    {a : A → UnitInterval} (ha : Measurable a)
    (ha' : ∀ b : A → UnitInterval, Measurable b → trial n x' y' R b ≤ trial n x' y' R a + ε) :
    |trial n x y R a-v| ≤ 4*((n:ℝ)+1)*(|x.val-x'.val|+|y.val-y'.val|) + ε := by
  rw [abs_of_nonpos (sub_nonpos.mpr (h.2 ⟨a,ha,rfl⟩))]
  obtain ⟨b,hb,rfl⟩ := h.1
  linarith only [ha' b hb,(abs_le.mp (trial_gap R n x y x' y' b)).2,
    (abs_le.mp (trial_gap R n x y x' y' a)).1]

#print axioms near_best
#print axioms near_best_error
end Response.SATModel.ReverseReport.Cavity
