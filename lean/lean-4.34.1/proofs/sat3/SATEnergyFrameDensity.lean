module

public import SATEnergyFrameAtoms
public import SATEnergyFixedWindowBridge
public import SATEnergyWordProjectionAtomsBase
@[expose] public section

/-! Fixed retained words are unique decoded atoms when every position
survives. A long variable word produces only singleton errors, paid
against its original degree tail. Limits are N, D, m in that order. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset MeasureTheory Filter Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn
set_option maxHeartbeats 420000
set_option maxRecDepth 5000

theorem copies_density {A T : Type} [Fintype T] (c : ℕ → T → ℕ) (r : T → CountedReport A)
    (w : CountedReport A) (p : T → ℝ)
    (h : ∀ t, Tendsto (fun N : ℕ => (c N t : ℝ) / N) atTop (𝓝 (p t)))
    (t : T) (ht : r t = w) (hu : ∀ u, r u = w → u ≠ t → p u = 0) :
    Tendsto (fun N : ℕ => (copies (c N) r w : ℝ) / N) atTop (𝓝 (p t)) := by
  have ha := tendsto_finsetSum (univ.filter (fun i => r i = w)) (fun u _ => h u)
  have he : ∑ u ∈ univ.filter (fun i => r i = w), p u = p t := by
    apply sum_eq_single_of_mem _ (mem_filter.mpr ⟨mem_univ t,ht⟩)
    exact fun u h' => hu _ (mem_filter.mp h').2
  simpa only [copies,Nat.cast_sum,Finset.sum_div,he] using ha

variable {Y : Type} [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {d : ℕ} {φ : LiteralEdgeReport d → Y}

omit [Nonempty Y] in
theorem actual_copies_clause (φ : LiteralEdgeReport d → Y) (w : CountedReport (Bool × Y))
    (h3 : w.1 = 3) :
    Tendsto (fun N : ℕ => (copies (typedCeil N (actualClWordRates d φ)) exactClauseWord w : ℝ) / N)
      atTop (𝓝 ((cutActualClauseLaw d φ).real {w})) := by
  let t : ExactClauseWord (Bool × Y) := ⟨⟨w,h3.le⟩,h3⟩
  have h := copies_density (fun N => typedCeil N (actualClWordRates d φ)) exactClauseWord w
    (actualClWordRates d φ) (fun j => typed_ceil_density _ j ENNReal.toReal_nonneg) t rfl
    (fun u hu hne => False.elim (hne (Subtype.ext (Subtype.ext hu))))
  have he : actualClWordRates d φ t = (cutActualClauseLaw d φ).real {w} :=
    boundedWordFrequency_at_real_atom _ _ t.val
  rwa [he] at h

theorem actual_copies_variable (hφ : Measurable φ) (D : ℕ) (w : CountedReport (Bool × Y))
    (hD : w.1 ≤ D) :
    Tendsto (fun N : ℕ => (copies (actualVariableRoundedRows d D N φ)
      (actualVariableRowsWithDeficit D) w : ℝ) / N)
      atTop (𝓝 ((cutActualVariableLaw d D φ).real {w})) := by
  let t : actualVarWordType Y D := ⟨w,hD.trans (le_max_left _ _)⟩
  have hu : ∀ u, actualVariableRowsWithDeficit D u = w → u ≠ Sum.inl t →
      actualVariableProjectedRates d D φ u = 0 := by
    rintro (u | a) he hne
    · exact False.elim (hne (congrArg Sum.inl (Subtype.ext he)))
    · rfl
  have h := copies_density (fun N => actualVariableRoundedRows d D N φ)
    (actualVariableRowsWithDeficit D) w (actualVariableProjectedRates d D φ)
    (actualVariableRoundedRows_density d D hφ) (.inl t) rfl hu
  have he : actualVariableProjectedRates d D φ (.inl t) = (cutActualVariableLaw d D φ).real {w} :=
    boundedWordFrequency_at_real_atom _ _ t
  rwa [he] at h

variable (e : LiteralEdgeReport d ↪ ℕ)

theorem retained_letters (w : CountedReport (SignedLiteralEdgeReport d)) :
    ∀ᶠ m : ℕ in atTop, ∀ i, ∀ x, keep d e m x = keep d e m (w.2 i) ↔ x = w.2 i := by
  have ht := eventually_all.mpr (fun i => keep_isolates d e (w.2 i))
  exact ht.mono fun _ h i x => ⟨h i x,fun h' => congrArg _ h'⟩

theorem retained_mass (μ : Measure (CountedReport (SignedLiteralEdgeReport d)))
    (w : CountedReport (SignedLiteralEdgeReport d)) :
    ∀ᶠ m : ℕ in atTop, (Measure.map (rawRead (keep d e m)) μ).real {rawRead (keep d e m) w} =
      μ.real {w} := by
  filter_upwards [retained_letters e w] with m hm
  let : MeasurableSingletonClass (CountedReport (Bool × Payload m)) := countedReport_singleton
  have h : Measurable (keep d e m) := measurable_of_countable _
  rw [Measure.real,Measure.map_apply (rawRead_meas h) (measurableSet_singleton _),
    rawRead_preimage_retained_word w hm]
  rfl

theorem split_limit (hφ : Measurable φ) (w : CountedReport (Bool × Y)) :
    Tendsto (fun D => (cutActualVariableLaw d D φ).real {w}) atTop
      (𝓝 ((actualProjectedVariableLaw d φ).real {w})) := by
  let μ := actualProjectedVariableLaw d φ
  let : IsProbabilityMeasure μ := actualProjectedVariableLaw_probability d hφ
  let : MeasurableSingletonClass (CountedReport (Bool × Y)) := countedReport_singleton
  have hlim : Tendsto (fun D => μ.real {w} + (largeWordSocketBudget μ D).toReal) atTop
      (𝓝 (μ.real {w})) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := μ.real {w})).add (actualProjectedVariableLaw_tail_toZero d hφ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop w.1] with D hD
    let := cutActualVariableLaw_finite d D hφ
    exact ENNReal.toReal_mono (measure_ne_top (cutActualVariableLaw d D φ) _) (split_atom_ge μ D w hD)
  · refine Eventually.of_forall fun D => ?_
    have hm := measure_ne_top μ {w}
    have hd := actualProjectedVariableLaw_tail_finite d D hφ
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm,hd⟩)
      (split_word_measure_le_paid μ D (measurableSet_singleton w))).trans_eq (ENNReal.toReal_add hm hd)

#print axioms split_limit
end Response.SATModel.EnergyBridge.WindowTrace
