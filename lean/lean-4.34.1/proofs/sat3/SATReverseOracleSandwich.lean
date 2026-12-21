module

public import SATReverseOraclePolicy
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {A : Type} [MeasurableSpace A]

def Near (n : ℕ) (R : Family d A) (a : Policy d A) (ε : ℝ) :=
  ∀ z, scoreTop n (finiteShapeField d z.1.1) (finiteShapeField d z.1.2) (R z) ≤
    trial n (finiteShapeField d z.1.1) (finiteShapeField d z.1.2) (R z) (a z) + ε

def cost (d n : ℕ) := ((n:ℝ)+1)*residualBill d + 2*((n:ℝ)+1)*(meanGap d+meanGap d)

variable (R : Family d A) [∀ z i k,IsProbabilityMeasure (R z i k)]

theorem near_policy (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Policy d A, (∀ z,Measurable (a z)) ∧ Near n R a ε := by
  choose a hm ha using (fun z : Place d=>near_best (R z) n
    (finiteShapeField d z.1.1) (finiteShapeField d z.1.2) he)
  exact ⟨a,hm,fun z=>scoreTop_le _ (ha z)⟩

theorem near_right (K : Arms d) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Shape d→Output d→UnitInterval, (∀ z, Measurable (a z)) ∧
      Near n K.familyC (fun z=>a z.1) ε := by
  obtain ⟨a,hm,ha⟩ := near_policy K.familyC n he
  exact ⟨fun z=>a (z,false,false),fun z=>hm (z,false,false),fun z=>ha (z.1,false,false)⟩

theorem bid_int (n j : ℕ) (a : Policy d A) : Integrable (bid n j R a) fields := by
  refine Integrable.of_bound (bid_meas _ _ _ _).aestronglyMeasurable ((n:ℝ)+1) (.of_forall fun p=>?_)
  rw [Real.norm_eq_abs,bid,abs_mul,abs_of_nonneg (power_mem j _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (power_mem j _).2).trans (trial_abs _ _ _ _ _)

theorem top_int (n j : ℕ) :
    Integrable (fun p=>display n j (wholeShapeField d p.1.1) (wholeShapeField d p.1.2) (R (frame d p))) fields := by
  have h := (measurable_of_countable (fun u : Place d=>display n j
    (finiteShapeField d u.1.1) (finiteShapeField d u.1.2) (R u))).comp (frame_meas d)
  exact Integrable.of_bound h.aestronglyMeasurable ((n:ℝ)+1)
    (.of_forall fun z=>by rw [Real.norm_eq_abs];exact display_abs _ _ _ _ _)

theorem witness_upper (n j : ℕ) {a : Policy d A} (ha : ∀ z,Measurable (a z)) (i : Fin 3) :
    witness n j R a i ≤ bill d n j R + cost d n := by
  rw [add_comm,←sub_le_iff_le_add]
  refine (sub_le_sub_left (integral_mono (bid_int R n j a) (top_int R n j) ?_) _).trans
    (abs_le.mp (witness_gap R n j a i)).2
  intro z
  exact mul_le_mul_of_nonneg_right (trial_le _ _ _ _ (ha _)) (power_mem j _).1

theorem witness_lower (n j : ℕ) {a : Policy d A} {ε : ℝ} (he : 0 < ε) (ha : Near n R a ε)
    (i : Fin 3) : bill d n j R ≤ witness n j R a i + cost d n + ε := by
  have h := (abs_le.mp (witness_gap R n j a i)).1
  have hi : bill d n j R ≤ ∫ z,bid n j R a z + ε ∂fields := by
    refine integral_mono (top_int R n j) ((bid_int R n j a).add (integrable_const _)) fun z=>?_
    have hw := power_mem j (frame d z).1
    exact (mul_le_mul_of_nonneg_right (ha (frame d z)) hw.1).trans (by
      rw [add_mul];exact add_le_add le_rfl (mul_le_of_le_one_right he.le hw.2))
  rw [integral_add (bid_int R n j a) (integrable_const _),integral_const,probReal_univ,one_smul] at hi
  exact hi.trans (add_le_add (by unfold cost;linarith only [h]) le_rfl)

#print axioms witness_upper
#print axioms witness_lower
end Response.SATModel.ReverseReport.Cavity
