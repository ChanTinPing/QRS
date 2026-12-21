module

public import SATEnergyFixedWindowPositiveAtomsDraft
@[expose] public section

/-! A normalized law of a whole adaptive window, not just a partial-cylinder
bound. The state can contain the ordered queue, its remaining depths and all
previous answers. The state update is deterministic after reading an answer.
No convergence condition is imposed off the reachable support. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Set

namespace Response.SATModel.EnergyBridge.WindowTrace

variable {S Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

local instance listSpace (α : Type) : MeasurableSpace (List α) := ⊤
local instance listSingle (α : Type) : MeasurableSingletonClass (List α) :=
  ⟨fun _ => trivial⟩

def law (Q : S → Measure Y) (next : S → Y → S) : ℕ → S → Measure (List Y)
  | 0, _ => Measure.dirac []
  | k+1, s => Measure.sum fun y : Y =>
      Q s {y} • Measure.map (List.cons y) (law Q next k (next s y))

theorem probability (Q : S → Measure Y) (next : S → Y → S)
    (hQ : ∀ s, IsProbabilityMeasure (Q s)) (k : ℕ) (s : S) :
    IsProbabilityMeasure (law Q next k s) := by
  induction k generalizing s with
  | zero => rw [law]; infer_instance
  | succ k ih =>
    constructor
    rw [law,Measure.sum_apply _ MeasurableSet.univ]
    have h (y : Y) : (Q s {y} • Measure.map (List.cons y)
        (law Q next k (next s y))) Set.univ = Q s {y} := by
      let := ih (next s y)
      rw [_root_.smul_apply,smul_eq_mul,
        Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        Set.preimage_univ,measure_univ,mul_one]
    simp_rw [h]
    let := hQ s
    simpa only [Set.indicator_univ,measure_univ] using
      ((Q s).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ)

omit [MeasurableSingletonClass Y] in
theorem mass_cons (Q : S → Measure Y) (next : S → Y → S)
    (k : ℕ) (s : S) (y : Y) (l : List Y) :
    law Q next (k+1) s {y :: l} =
      Q s {y} * law Q next k (next s y) {l} := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single y]
  · rw [_root_.smul_apply,smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (List.cons y) ⁻¹' {y :: l} = {l} := by
      ext t
      simp
    rw [he]
  · intro z hz
    rw [_root_.smul_apply,smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have he : (List.cons z) ⁻¹' {y :: l} = (∅ : Set (List Y)) := by
      ext t
      simp [hz]
    rw [he,measure_empty,mul_zero]

omit [MeasurableSingletonClass Y] in
theorem no_empty (Q : S → Measure Y) (next : S → Y → S)
    (k : ℕ) (s : S) : law Q next (k+1) s {[]} = 0 := by
  rw [law,Measure.sum_apply _ (measurableSet_singleton _)]
  apply (_root_.tsum_eq_zero_iff (α := ENNReal)).mpr
  intro z
  rw [_root_.smul_apply,smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (List.cons z) ⁻¹' {[]} = (∅ : Set (List Y)) := by
    ext t
    simp
  rw [he,measure_empty,mul_zero]

omit [MeasurableSingletonClass Y] in
theorem atom_limit (Q : S → Measure Y) (P : ℕ → S → Measure Y) (next : S → Y → S)
    (Live : S → Prop)
    (step : ∀ s, Live s → ∀ y : Y, 0 < (Q s).real {y} → Live (next s y))
    (lim : ∀ s, Live s → ∀ y : Y, 0 < (Q s).real {y} →
      Tendsto (fun n => (P n s).real {y}) atTop (𝓝 ((Q s).real {y})))
    (k : ℕ) (s : S) (hs : Live s) (l : List Y)
    (h : 0 < (law Q next k s).real {l}) :
    Tendsto (fun n => (law (P n) next k s).real {l}) atTop
      (𝓝 ((law Q next k s).real {l})) := by
  induction k generalizing s l with
  | zero => simp only [law]; exact tendsto_const_nhds
  | succ k ih =>
    cases l with
    | nil => simp only [Measure.real,no_empty,ENNReal.toReal_zero,lt_self_iff_false] at h
    | cons y l =>
      simp only [Measure.real,mass_cons,ENNReal.toReal_mul] at h ⊢
      have hy : 0 < (Q s).real {y} :=
        pos_of_mul_pos_left h ENNReal.toReal_nonneg
      have hl : 0 < (law Q next k (next s y)).real {l} :=
        pos_of_mul_pos_right h ENNReal.toReal_nonneg
      exact (lim s hs y hy).mul (ih (next s y) (step s hs y hy) l hl)

theorem events (Q : S → Measure Y) (P : ℕ → S → Measure Y) (next : S → Y → S)
    (hQ : ∀ s, IsProbabilityMeasure (Q s)) (hP : ∀ n s, IsProbabilityMeasure (P n s))
    (Live : S → Prop)
    (step : ∀ s, Live s → ∀ y : Y, 0 < (Q s).real {y} → Live (next s y))
    (lim : ∀ s, Live s → ∀ y : Y, 0 < (Q s).real {y} →
      Tendsto (fun n => (P n s).real {y}) atTop (𝓝 ((Q s).real {y})))
    (k : ℕ) (s : S) (hs : Live s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Set (List Y),
      |(law (P n) next k s).real E - (law Q next k s).real E| < ε := by
  let := probability Q next hQ k s
  let : ∀ n, IsProbabilityMeasure (law (P n) next k s) :=
    fun n => probability (P n) next (hP n) k s
  have hall := CensusReturn.fixedWindow_events_of_positive_atoms
    (law Q next k s) (fun n => law (P n) next k s)
    (atom_limit Q P next Live step lim k s hs) he
  filter_upwards [hall] with n hn E
  exact hn E (Set.to_countable E).measurableSet

#print axioms probability
#print axioms mass_cons
#print axioms atom_limit
#print axioms events

end Response.SATModel.EnergyBridge.WindowTrace
