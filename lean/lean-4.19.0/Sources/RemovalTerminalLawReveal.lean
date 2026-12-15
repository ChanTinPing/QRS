import PriorityClockLaw

/-! Product clock factorization for a fixed realized reveal scope and transcript
cell. A cell must be determined by the read coordinates alone. This statement
covers realized adaptive cells satisfying that locality condition. -/
namespace JSP960.RemovalTerminalLaw

open MeasureTheory Set PriorityClockLaw
open scoped ENNReal

variable {I : Type*} [Fintype I] (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- For a possible realized read set, a measurable transcript event obtained
    solely from those clocks factors against every joint unread-clock test. -/
theorem read_unread_factor (read : I → Prop) [DecidablePred read]
    (A : Set ({i : I // read i} → ℝ)) (B : Set ({i : I // ¬read i} → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    clockMeasure μ
      {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
        (fun (i : {i : I // ¬read i}) => x i) ∈ B} =
      (Measure.pi (fun _ : {i : I // read i} => μ)) A *
        (Measure.pi (fun _ : {i : I // ¬read i} => μ)) B := by
  have hp := measurePreserving_piEquivPiSubtypeProd (fun _ : I => μ) read
  exact (hp.measure_preimage (hA.prod hB).nullMeasurableSet).trans (Measure.prod_prod A B)

/-- The probability of the read-side transcript itself. -/
theorem read_cell_mass (read : I → Prop) [DecidablePred read]
    (A : Set ({i : I // read i} → ℝ)) (hA : MeasurableSet A) :
    clockMeasure μ {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A} =
      (Measure.pi (fun _ : {i : I // read i} => μ)) A := by
  simpa only [mem_univ, and_true, measure_univ, mul_one] using
    read_unread_factor μ read A Set.univ hA MeasurableSet.univ

/-- The complete joint law of all unread clocks, conditional on any
    positive-mass read-local transcript cell, is the original product. -/
theorem unread_given_read_cell (read : I → Prop) [DecidablePred read]
    (A : Set ({i : I // read i} → ℝ)) (B : Set ({i : I // ¬read i} → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpos : (Measure.pi (fun _ : {i : I // read i} => μ)) A ≠ 0) :
    clockMeasure μ
      {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
        (fun (i : {i : I // ¬read i}) => x i) ∈ B} /
      clockMeasure μ {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A} =
      (Measure.pi (fun _ : {i : I // ¬read i} => μ)) B := by
  rw [read_unread_factor μ read A B hA hB, read_cell_mass μ read A hA, mul_comm]
  exact ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)


/-- A finite adaptive reader. The next index depends only on the current
    transcript; the reader may stop early. The transcript is newest first. -/
def runReader {Y : Type*} (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) (x : I → ℝ) :
    ℕ → List (I × Y) → List (I × Y)
  | 0, tr => tr
  | k + 1, tr =>
    match query tr with
    | none => tr
    | some i => runReader query obs x k ((i, obs i (x i)) :: tr)

omit [Fintype I] in
theorem initial_mem_runReader {Y : Type*} (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) (x : I → ℝ) (k : ℕ) (tr : List (I × Y)) :
    ∀ p ∈ tr, p ∈ runReader query obs x k tr := by
  induction k generalizing tr with
  | zero => exact fun _ h => h
  | succ k ih =>
    cases h : query tr with
    | none => simp [runReader, h]
    | some i =>
      intro p hp
      simpa [runReader, h] using
        ih ((i, obs i (x i)) :: tr) p (List.mem_cons_of_mem _ hp)

omit [Fintype I] in
theorem runReader_local {Y : Type*} (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) {x y : I → ℝ} (k : ℕ) (tr : List (I × Y))
    (h : ∀ p ∈ runReader query obs x k tr, x p.1 = y p.1) :
    runReader query obs x k tr = runReader query obs y k tr := by
  induction k generalizing tr with
  | zero => rfl
  | succ k ih =>
    cases hq : query tr with
    | none => simp [runReader, hq]
    | some i =>
      have hp : (i, obs i (x i)) ∈ runReader query obs x (k+1) tr := by
        simp only [runReader, hq]
        exact initial_mem_runReader query obs x k _ _ (by simp)
      have he : x i = y i := h _ hp
      have ht : runReader query obs x k ((i, obs i (x i)) :: tr) =
          runReader query obs y k ((i, obs i (x i)) :: tr) :=
        ih _ (by simpa only [runReader, hq] using h)
      simpa only [runReader, hq, ← he] using ht


/-- Any arbitrary fill for the unread clocks gives the same transcript
    whenever the proposed transcript only names the read coordinates. -/
def fillUnread (read : I → Prop) [DecidablePred read]
    (a : {i : I // read i} → ℝ) : I → ℝ :=
  fun i => if hi : read i then a ⟨i, hi⟩ else 0

omit [Fintype I] in
theorem runReader_local_cell {Y : Type*} (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) (k : ℕ) (tr : List (I × Y))
    (read : I → Prop) [DecidablePred read]
    (hread : ∀ p ∈ tr, read p.1) (x : I → ℝ) :
    runReader query obs x k [] = tr ↔
      runReader query obs (fillUnread read (fun i => x i)) k [] = tr := by
  have hfill : ∀ p ∈ tr, fillUnread read (fun i => x i) p.1 = x p.1 := by
    intro p hp
    simp [fillUnread, hread p hp]
  constructor
  · intro h
    rw [← h]
    exact (runReader_local query obs k [] (fun p hp => (hfill p (h ▸ hp)).symm)).symm
  · intro h
    rw [← h]
    exact (runReader_local query obs k [] (fun p hp => hfill p (h ▸ hp))).symm

/-- Conditional on a positive-mass measurable adaptive transcript cell, the
    full product law of untouched clocks is unchanged. Here every selected
    coordinate must be recorded in the transcript, and the complement of the
    read scope specifies the clocks to which the conclusion applies. -/
theorem unread_given_adaptive_transcript {Y : Type*}
    (query : List (I × Y) → Option I) (obs : I → ℝ → Y)
    (k : ℕ) (tr : List (I × Y)) (read : I → Prop) [DecidablePred read]
    (hread : ∀ p ∈ tr, read p.1)
    (B : Set ({i : I // ¬read i} → ℝ)) (hB : MeasurableSet B)
    (hA : MeasurableSet {a | runReader query obs (fillUnread read a) k [] = tr})
    (hpos : (Measure.pi (fun _ : {i : I // read i} => μ))
      {a | runReader query obs (fillUnread read a) k [] = tr} ≠ 0) :
    clockMeasure μ {x : I → ℝ | runReader query obs x k [] = tr ∧
      (fun (i : {i : I // ¬read i}) => x i) ∈ B} /
      clockMeasure μ {x : I → ℝ | runReader query obs x k [] = tr} =
      (Measure.pi (fun _ : {i : I // ¬read i} => μ)) B := by
  have h := unread_given_read_cell μ read _ B hA hB hpos
  convert h using 3 <;> ext x <;>
    simp only [Set.mem_setOf_eq, runReader_local_cell query obs k tr read hread x]


section Prefix
open scoped BigOperators

/-- One clock conditioned to be strictly after the deterministic checkpoint. -/
noncomputable def lateClock (s : ℝ) : Measure ℝ :=
  (μ (Ioi s))⁻¹ • μ.restrict (Ioi s)

theorem lateClock_univ (s : ℝ) (hpos : μ (Ioi s) ≠ 0) : lateClock μ s Set.univ = 1 := by
  rw [lateClock, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]

/-- Normalizing the all-unopened event gives the product of the normalized
    one-coordinate tail laws, on the whole product measurable space. -/
theorem late_product (s : ℝ) (hpos : μ (Ioi s) ≠ 0) :
    (clockMeasure μ (Set.univ.pi (fun _ : I => Ioi s)))⁻¹ •
      (clockMeasure μ).restrict (Set.univ.pi (fun _ : I => Ioi s)) =
        Measure.pi (fun _ : I => lateClock μ s) := by
  classical
  letI : IsProbabilityMeasure (lateClock μ s) := ⟨lateClock_univ μ s hpos⟩
  symm
  apply Measure.pi_eq
  intro T hT
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hT),
    ← Set.pi_inter_distrib]
  simp only [clockMeasure, Measure.pi_pi, lateClock, Measure.smul_apply,
    Measure.restrict_apply (hT _), smul_eq_mul]
  -- Rewrite the product of denominators and numerators separately.
  rw [ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inl hpos), ← Finset.prod_mul_distrib]

/-- Fixed checkpoint and fixed realized opened set. The read-side event may
    contain arbitrary additional history obtained entirely among opened clocks.
    The unopened clocks are conditioned to exceed the cutoff, not resampled
    from the original unconditional law. -/
theorem unread_given_time_prefix (s : ℝ) (hpos : μ (Ioi s) ≠ 0)
    (read : I → Prop) [DecidablePred read]
    (A : Set ({i : I // read i} → ℝ)) (B : Set ({i : I // ¬read i} → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : (Measure.pi (fun _ : {i : I // read i} => μ)) A ≠ 0) :
    let late := Set.univ.pi (fun _ : {i : I // ¬read i} => Ioi s)
    clockMeasure μ {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
      (fun (i : {i : I // ¬read i}) => x i) ∈ B ∩ late} /
    clockMeasure μ {x : I → ℝ | (fun (i : {i : I // read i}) => x i) ∈ A ∧
      (fun (i : {i : I // ¬read i}) => x i) ∈ late} =
      (Measure.pi (fun _ : {i : I // ¬read i} => lateClock μ s)) B := by
  dsimp only
  let late : Set ({i : I // ¬read i} → ℝ) := Set.univ.pi (fun _ => Ioi s)
  have hlate : MeasurableSet late := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  rw [read_unread_factor μ read A (B ∩ late) hA (hB.inter hlate),
      read_unread_factor μ read A late hA hlate]
  have hprod := congrArg (fun (ν : Measure ({i : I // ¬read i} → ℝ)) => ν B)
    (late_product (I := {i : I // ¬read i}) μ s hpos)
  dsimp only at hprod
  rw [Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul] at hprod
  rw [← hprod]
  change (_ * clockMeasure μ (B ∩ late)) / (_ * clockMeasure μ late) =
    (clockMeasure μ late)⁻¹ * clockMeasure μ (B ∩ late)
  rw [ENNReal.mul_div_mul_left, div_eq_mul_inv, mul_comm]
  · exact hApos
  · exact measure_ne_top _ _

end Prefix

section MeasurableReader

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] [Countable Y]

omit [Fintype I] in
/-- Measurability of transcript cells, for any finite-depth adaptive reader
    with countably many possible values at a read and measurable observations. -/
theorem measurable_runReader_cell (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) (hobs : ∀ i, Measurable (obs i))
    (clock : Ω → I → ℝ) (hc : ∀ i, Measurable fun ω => clock ω i)
    (k : ℕ) (tr final : List (I × Y)) :
    MeasurableSet {ω | runReader query obs (clock ω) k tr = final} := by
  classical
  induction k generalizing tr with
  | zero =>
    have hset : {ω : Ω | runReader query obs (clock ω) 0 tr = final} =
        (if tr = final then Set.univ else ∅) := by
      ext ω
      by_cases h : tr = final <;> simp [runReader, h]
    rw [hset]
    split <;> simp
  | succ k ih =>
    cases hq : query tr with
    | none =>
      have hset : {ω : Ω | runReader query obs (clock ω) (k+1) tr = final} =
          {ω : Ω | runReader query obs (clock ω) 0 tr = final} := by
        simp [runReader, hq]
      rw [hset]
      by_cases ht : tr = final <;> simp [runReader, ht]
    | some i =>
      have hset : {ω : Ω | runReader query obs (clock ω) (k+1) tr = final} =
          ⋃ y : Y, {ω : Ω | obs i (clock ω i) = y} ∩
            {ω : Ω | runReader query obs (clock ω) k ((i,y) :: tr) = final} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, runReader, hq]
        constructor
        · intro h
          exact ⟨_, rfl, h⟩
        · rintro ⟨y, rfl, h⟩
          exact h
      rw [hset]
      exact MeasurableSet.iUnion fun y =>
        (((hobs i).comp (hc i)) (measurableSet_singleton y)).inter (ih _)

omit [Fintype I] in
theorem measurable_fillUnread (read : I → Prop) [DecidablePred read] (i : I) :
    Measurable (fun a : ({i : I // read i} → ℝ) => fillUnread read a i) := by
  by_cases hi : read i
  · simpa [fillUnread, hi] using (measurable_pi_apply (⟨i, hi⟩ : {i : I // read i}))
  · simp [fillUnread, hi, measurable_const]



/-- Canonical opened-side transcript cylinder at a checkpoint: all coordinates
    in the declared scope have opened, and the adaptive reader returns the
    prescribed transcript. -/
def openedTranscriptCell (s : ℝ) (query : List (I × Y) → Option I)
    (obs : I → ℝ → Y) (k : ℕ) (tr : List (I × Y))
    (read : I → Prop) [DecidablePred read] : Set ({i : I // read i} → ℝ) :=
  Set.univ.pi (fun _ => Iic s) ∩
    {a | runReader query obs (fillUnread read a) k [] = tr}

theorem measurable_openedTranscriptCell (s : ℝ)
    (query : List (I × Y) → Option I) (obs : I → ℝ → Y)
    (hobs : ∀ i, Measurable (obs i)) (k : ℕ) (tr : List (I × Y))
    (read : I → Prop) [DecidablePred read] :
    MeasurableSet (openedTranscriptCell s query obs k tr read) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Iic).inter
    (measurable_runReader_cell query obs hobs (fillUnread read) (measurable_fillUnread read) k [] tr)

/-- Unopened clocks at a fixed thin checkpoint have the independent truncated
    law even after conditioning on a concrete adaptive transcript among the
    opened clocks. Observe either an individual clock event or an arbitrary
    measurable joint event on the entire unopened array. -/
theorem unread_given_thin_transcript (s : ℝ) (hpos : μ (Ioi s) ≠ 0)
    (query : List (I × Y) → Option I) (obs : I → ℝ → Y)
    (hobs : ∀ i, Measurable (obs i)) (k : ℕ) (tr : List (I × Y))
    (read : I → Prop) [DecidablePred read] (hread : ∀ p ∈ tr, read p.1)
    (hcell : (Measure.pi (fun _ : {i : I // read i} => μ))
      (openedTranscriptCell s query obs k tr read) ≠ 0)
    (B : Set ({i : I // ¬read i} → ℝ)) (hB : MeasurableSet B) :
    let C := {x : I → ℝ | (∀ i, read i ↔ x i ≤ s) ∧ runReader query obs x k [] = tr}
    clockMeasure μ (C ∩ {x | (fun (i : {i : I // ¬read i}) => x i) ∈ B}) /
      clockMeasure μ C = (Measure.pi (fun _ : {i : I // ¬read i} => lateClock μ s)) B := by
  dsimp only
  have h := unread_given_time_prefix μ s hpos read (openedTranscriptCell s query obs k tr read)
    B (measurable_openedTranscriptCell s query obs hobs k tr read) hB hcell
  dsimp only at h
  have he (x : I → ℝ) : (∀ i, read i ↔ x i ≤ s) ↔
      (∀ i : {i : I // read i}, x i ≤ s) ∧ (∀ i : {i : I // ¬read i}, s < x i) := by
    constructor
    · intro hh
      exact ⟨fun i => (hh i).mp i.2, fun i => lt_of_not_ge (fun hi => i.2 ((hh i).mpr hi))⟩
    · rintro ⟨hl, hh⟩ i
      by_cases hi : read i
      · exact iff_of_true hi (hl ⟨i, hi⟩)
      · exact iff_of_false hi (not_le_of_gt (hh ⟨i, hi⟩))
  convert h using 3 <;> ext x <;>
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, he, openedTranscriptCell, Set.mem_pi,
      Set.mem_univ, forall_true_left, Set.mem_Iic, Set.mem_Ioi,
      ← runReader_local_cell query obs k tr read hread x] <;> tauto

end MeasurableReader
end JSP960.RemovalTerminalLaw
