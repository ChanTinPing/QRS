module

public import SATEnergyActualMacroSlack
public import SATEnergyRoundedIdealColour
public import Mathlib.Topology.Algebra.Order.Field
@[expose] public section

/-!
Fixed physical report depth, finite payload projection and
degree cutoff. The varying N rounds one macro; it is not the physical
repeat count t. This compares literal finite ideal colour reads and
fixed cylinders built from them, not the physical matching or a BP
limit at increasing depth.
-/

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open Finset Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

section WeightedRead

variable {A W : Type} [Fintype W]

/-- Weighted read at a literal marked position of the requested colour.
The ratio is defined even before a finite colour fibre is inhabited;
the nonempty-fibre lemma below justifies using its conditional law. -/
def markedColourRead (w : W → CountedReport A) (ν : W → ℝ) (a : A)
    (f : (t : W) → Fin (w t).1 → ℝ) : ℝ :=
  (∑ t, ν t * ∑ i : {j : Fin (w t).1 // (w t).2 j = a}, f t i.val) /
    (∑ t, ν t * (finitePortCount (w t) a : ℝ))

theorem roundedColourRead_tendsto
    (c : ℕ → W → ℕ) (w : W → CountedReport A) (ν : W → ℝ) (a : A)
    (f : (t : W) → Fin (w t).1 → ℝ)
    (hc : ∀ t, Tendsto (fun N : ℕ => (c N t : ℝ) / N) atTop (𝓝 (ν t)))
    (ha : 0 < ∑ t, ν t * (finitePortCount (w t) a : ℝ)) :
    Tendsto (fun N => markedColourRead w (fun t => c N t) a f)
      atTop (𝓝 (markedColourRead w ν a f)) := by
  let p : W → ℝ := fun t => ∑ i : {j : Fin (w t).1 // (w t).2 j = a}, f t i.val
  let q : W → ℝ := fun t => finitePortCount (w t) a
  have hh (g : W → ℝ) :
      Tendsto (fun N : ℕ => ∑ t, ((c N t : ℝ) / N) * g t) atTop
        (𝓝 (∑ t, ν t * g t)) :=
    tendsto_finsetSum Finset.univ (fun t _ => (hc t).mul_const (g t))
  refine ((hh p).div (hh q) ha.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change (∑ t, ((c N t : ℝ) / N) * p t) / (∑ t, ((c N t : ℝ) / N) * q t) =
    (∑ t, (c N t : ℝ) * p t) / (∑ t, (c N t : ℝ) * q t)
  simp_rw [div_mul_eq_mul_div₀, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN.ne') _ _

theorem eventually_roundedColourFibre_nonempty
    (c : ℕ → W → ℕ) (w : W → CountedReport A) (ν : W → ℝ) (a : A)
    (hc : ∀ t, Tendsto (fun N : ℕ => (c N t : ℝ) / N) atTop (𝓝 (ν t)))
    (ha : 0 < ∑ t, ν t * (finitePortCount (w t) a : ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      Nonempty {q : CountedWordPorts (c N) w // countedWordPortColour (c N) w q = a} := by
  have hG : Tendsto (fun N : ℕ =>
      ∑ t, ((c N t : ℝ) / N) * (finitePortCount (w t) a : ℝ)) atTop
        (𝓝 (∑ t, ν t * (finitePortCount (w t) a : ℝ))) :=
    tendsto_finsetSum Finset.univ (fun t _ => (hc t).mul_const (finitePortCount (w t) a : ℝ))
  filter_upwards [hG.eventually (lt_mem_nhds ha), eventually_gt_atTop (0 : ℕ)] with N hN hpos
  change 0 < ∑ t, ((c N t : ℝ) / N) * (finitePortCount (w t) a : ℝ) at hN
  simp_rw [div_mul_eq_mul_div₀, ← Finset.sum_div] at hN
  have hR : (0 : ℝ) < ∑ t, (c N t : ℝ) * finitePortCount (w t) a :=
    (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hpos)).mp hN
  have hNat : 0 < ∑ t, c N t * finitePortCount (w t) a := by exact_mod_cast hR
  apply Fintype.card_pos_iff.mp
  rw [← Nat.card_eq_fintype_card, countedWordPortColour_count]
  exact hNat

theorem average_roundedColourRead_eq (c : W → ℕ) (w : W → CountedReport A) (a : A)
    [Nonempty {q : CountedWordPorts c w // countedWordPortColour c w q = a}]
    (f : (t : W) → Fin (w t).1 → ℝ) :
    Probe.avg (Probe.uniform {q : CountedWordPorts c w // countedWordPortColour c w q = a})
      (fun q => f q.val.1.1 q.val.2) = markedColourRead w (fun t => c t) a f := by
  simpa only [markedColourRead, Nat.cast_sum, Nat.cast_mul] using
    (average_realRoundedColourFibre c w a f)

/-- Use the actual finite conditional-law average on every inhabited
colour. Its zero case will not be used in a positive limiting colour. -/
def conditionalMarkedColourRead (c : W → ℕ) (w : W → CountedReport A) (a : A)
    (f : (t : W) → Fin (w t).1 → ℝ) : ℝ :=
  if hs : Nonempty {q : CountedWordPorts c w // countedWordPortColour c w q = a} then
    letI := hs
    Probe.avg (Probe.uniform {q : CountedWordPorts c w // countedWordPortColour c w q = a})
      (fun q => f q.val.1.1 q.val.2)
  else 0

theorem actual_conditional_roundedColourRead_tendsto
    (c : ℕ → W → ℕ) (w : W → CountedReport A) (ν : W → ℝ) (a : A)
    (f : (t : W) → Fin (w t).1 → ℝ)
    (hc : ∀ t, Tendsto (fun N : ℕ => (c N t : ℝ) / N) atTop (𝓝 (ν t)))
    (ha : 0 < ∑ t, ν t * (finitePortCount (w t) a : ℝ)) :
    Tendsto (fun N => conditionalMarkedColourRead (c N) w a f)
      atTop (𝓝 (markedColourRead w ν a f)) := by
  refine (roundedColourRead_tendsto c w ν a f hc ha).congr' ?_
  filter_upwards [eventually_roundedColourFibre_nonempty c w ν a hc ha] with N hN
  let := hN
  rw [conditionalMarkedColourRead, dite_eq_left hN]
  exact (average_roundedColourRead_eq (c N) w a f).symm

/-- Isolate fitting preserves the actual conditional address, not merely
the limiting colour mass. The witness retains the local row and position. -/
def retainedColourReadEquiv (c : W → ℕ) (w : W → CountedReport A)
    (S : Finset (VariableRows c)) (hIso : ∀ r ∈ S, varRowDegree c w r = 0) (a : A) :
    {q : OrderedVariablePorts (retainedDegree S (varRowDegree c w)) //
      retainedTableColour c w S q = a} ≃
    {q : CountedWordPorts c w // countedWordPortColour c w q = a} :=
  Equiv.subtypeEquiv (retainSocketsEquiv S (varRowDegree c w) hIso) (fun _ => Iff.rfl)

theorem average_retainedColourRead_eq (c : W → ℕ) (w : W → CountedReport A)
    (S : Finset (VariableRows c)) (hIso : ∀ r ∈ S, varRowDegree c w r = 0) (a : A)
    [Nonempty {q : OrderedVariablePorts (retainedDegree S (varRowDegree c w)) //
      retainedTableColour c w S q = a}]
    (f : (t : W) → Fin (w t).1 → ℝ) :
    Probe.avg (Probe.uniform ({q : OrderedVariablePorts (retainedDegree S (varRowDegree c w)) //
      retainedTableColour c w S q = a}))
      (fun q => f q.val.1.val.1 q.val.2) =
      markedColourRead w (fun t => c t) a f := by
  let R := {q : OrderedVariablePorts (retainedDegree S (varRowDegree c w)) //
    retainedTableColour c w S q = a}
  let Q := {q : CountedWordPorts c w // countedWordPortColour c w q = a}
  let e : R ≃ Q := retainedColourReadEquiv c w S hIso a
  let : Nonempty Q := Nonempty.map e (inferInstance : Nonempty R)
  let g : R → ℝ := fun q => f q.val.1.val.1 q.val.2
  let h : Q → ℝ := fun q => f q.val.1.1 q.val.2
  have hEq : (∑ r, g r) = ∑ q, h q :=
    Fintype.sum_equiv e g h (fun _ => rfl)
  calc
    _ = Probe.avg (Probe.uniform Q) h := by
      change Probe.avg (Probe.uniform R) g = Probe.avg (Probe.uniform Q) h
      unfold Probe.avg Probe.uniform
      simp only [← Finset.mul_sum, Fintype.card_congr e, hEq]
    _ = _ := average_roundedColourRead_eq c w a f

end WeightedRead

section ActualRoundedRows

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

abbrev actualProjectedVariableRows (Y : Type) (D : ℕ) :=
  actualVarWordType Y D ⊕ (Bool × Y)

def actualVariableRowsWithDeficit (D : ℕ) (w : actualProjectedVariableRows Y D) :
    CountedReport (Bool × Y) :=
  appendedSingletonRows (fun t : actualVarWordType Y D => t.val) w

def actualVariableRoundedRows (d D N : ℕ) (φ : LiteralEdgeReport d → Y) :
    actualProjectedVariableRows Y D → ℕ :=
  positiveRoundedVariableCount N (fun t : actualVarWordType Y D => t.val)
    exactClauseWord (actualVarWordRates d D φ) (actualClWordRates d φ)

def actualVariableProjectedRates (d D : ℕ) (φ : LiteralEdgeReport d → Y) :
    actualProjectedVariableRows Y D → ℝ :=
  Sum.elim (actualVarWordRates d D φ) (fun _ => 0)

/-- Deficit rows are present at the true finite scale, but have
vanishing rates at fixed finite projection and cutoff. -/
theorem actualVariableRoundedRows_density (d D : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) (w : actualProjectedVariableRows Y D) :
    Tendsto (fun N : ℕ => (actualVariableRoundedRows d D N φ w : ℝ) / N)
      atTop (𝓝 (actualVariableProjectedRates d D φ w)) := by
  rcases w with v | a
  · exact typed_floor_density (actualVarWordRates d D φ) v ENNReal.toReal_nonneg
  · let pv := actualVarWordRates d D φ
    let pc := actualClWordRates d φ
    let L := fun (v : actualVarWordType Y D) a => finitePortCount v.val a
    let R := fun (c : ExactClauseWord (Bool × Y)) a => finitePortCount (exactClauseWord c) a
    have hB := typed_deficit_density pv pc L R (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (actualFiniteProjectedRates_balance d D hφ)
    change Tendsto (fun N : ℕ => (typedSingletonDeficit N pv pc L R a : ℝ) / N)
      atTop (𝓝 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun N => by positivity) (Eventually.of_forall fun N => ?_)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact_mod_cast Finset.single_le_sum (f := typedSingletonDeficit N pv pc L R)
      (fun b _ => Nat.zero_le _) (mem_univ a)

/-- Ignore genuinely added deficit rows only in the limiting ideal
law, not in the actual rounded fibre. -/
theorem actualRoundedVariableColourRead_tendsto
    (d D : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) (a : Bool × Y)
    (f : (w : actualProjectedVariableRows Y D) → Fin (actualVariableRowsWithDeficit D w).1 → ℝ)
    (ha : 0 < realLeftSlots (actualVarWordRates d D φ) (fun w a => finitePortCount w.val a) a) :
    Tendsto (fun N : ℕ => conditionalMarkedColourRead (actualVariableRoundedRows d D N φ)
      (actualVariableRowsWithDeficit D) a f) atTop
      (𝓝 (markedColourRead (fun w : actualVarWordType Y D => w.val)
        (actualVarWordRates d D φ) a (fun w i => f (Sum.inl w) i))) := by
  have hpos : 0 < ∑ w, actualVariableProjectedRates d D φ w *
      (finitePortCount (actualVariableRowsWithDeficit D w) a : ℝ) := by
    simpa only [Fintype.sum_sum_type, actualVariableProjectedRates, actualVariableRowsWithDeficit,
      appendedSingletonRows, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      realLeftSlots] using ha
  have h := actual_conditional_roundedColourRead_tendsto (actualVariableRoundedRows d D · φ)
    (actualVariableRowsWithDeficit D) (actualVariableProjectedRates d D φ) a f
    (actualVariableRoundedRows_density d D hφ) hpos
  simp only [markedColourRead, Fintype.sum_sum_type, actualVariableProjectedRates,
    actualVariableRowsWithDeficit, appendedSingletonRows, Sum.elim_inl, Sum.elim_inr,
    zero_mul, Finset.sum_const_zero, add_zero] at h
  exact h

omit [Nonempty Y] [MeasurableSingletonClass Y] in
/-- The other side uses the actual exact three-position clause types. -/
theorem actualRoundedClauseColourRead_tendsto
    (d : ℕ) (φ : LiteralEdgeReport d → Y) (a : Bool × Y)
    (f : (w : ExactClauseWord (Bool × Y)) → Fin (exactClauseWord w).1 → ℝ)
    (ha : 0 < realRightSlots (actualClWordRates d φ) (fun w a => finitePortCount (exactClauseWord w) a) a) :
    Tendsto (fun N : ℕ => conditionalMarkedColourRead (typedCeil N (actualClWordRates d φ))
      exactClauseWord a f) atTop
      (𝓝 (markedColourRead exactClauseWord (actualClWordRates d φ) a f)) :=
  actual_conditional_roundedColourRead_tendsto (fun N => typedCeil N (actualClWordRates d φ)) exactClauseWord
    (actualClWordRates d φ) a f
    (fun w => typed_ceil_density (actualClWordRates d φ) w ENNReal.toReal_nonneg) ha

/-- Ordinary uniform clause root of the actual rounded table. Variable-side
isolate fitting does not enter this quantity. -/
def roundedClauseRootRead (d N : ℕ) (φ : LiteralEdgeReport d → Y)
    (f : ExactClauseWord (Bool × Y) → ℝ) : ℝ :=
  (∑ w, (typedCeil N (actualClWordRates d φ) w : ℝ) * f w) /
    (integerMacroCount (typedCeil N (actualClWordRates d φ)) : ℝ)

omit [Nonempty Y] [MeasurableSingletonClass Y] in
theorem roundedClauseRootRead_uniform (d N : ℕ) (φ : LiteralEdgeReport d → Y)
    [Nonempty (ClauseRows (typedCeil N (actualClWordRates d φ)))]
    (f : ExactClauseWord (Bool × Y) → ℝ) :
    Probe.avg (Probe.uniform (ClauseRows (typedCeil N (actualClWordRates d φ)))) (fun w => f w.1) =
      roundedClauseRootRead d N φ f := by
  unfold Probe.avg Probe.uniform roundedClauseRootRead integerMacroCount
  rw [← Finset.mul_sum]
  simp only [ClauseRows,CountedWordRows,Fintype.sum_sigma,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem actualRoundedClauseRootRead_tendsto (d : ℕ) {φ : LiteralEdgeReport d → Y}
    (hφ : Measurable φ) (f : ExactClauseWord (Bool × Y) → ℝ) :
    Tendsto (fun N : ℕ => roundedClauseRootRead d N φ f) atTop
      (𝓝 ((∑ w, actualClWordRates d φ w * f w) / Boundary.density)) := by
  have hA : Tendsto (fun N : ℕ => ∑ w,
      ((typedCeil N (actualClWordRates d φ) w : ℝ) / N) * f w) atTop
      (𝓝 (∑ w, actualClWordRates d φ w * f w)) :=
    tendsto_finsetSum _ (fun w _ =>
      (typed_ceil_density (actualClWordRates d φ) w ENNReal.toReal_nonneg).mul_const (f w))
  have hC := (actualProjected_population_limits d 1 hφ).2.1
  refine (hA.div hC Boundary.density_pos.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  unfold roundedClauseRootRead trueProjectedMacroM
  simp_rw [div_mul_eq_mul_div₀, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hN.ne') _ _

end ActualRoundedRows

section ColourSupport

variable {A C : Type} [Fintype C]

/-- At a zero limiting colour mass, ceil rounding cannot create a
positive-mass row of that colour. This is stronger than using an arbitrary
default on a nonexistent incoming colour. -/
private theorem ceil_zeroColour_sum (w : C → CountedReport A)
    (ν : C → ℝ) (hν : ∀ t, 0 ≤ ν t)
    (a : A) (ha : ∑ t, ν t * (finitePortCount (w t) a : ℝ) = 0) (N : ℕ) :
    ∑ t, typedCeil N ν t * finitePortCount (w t) a = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hc : finitePortCount (w t) a = 0
  · rw [hc,mul_zero]
  · have hterm : ν t * (finitePortCount (w t) a : ℝ) ≤ 0 := by
      rw [← ha]
      exact Finset.single_le_sum
        (fun u _ => mul_nonneg (hν u) (Nat.cast_nonneg (finitePortCount (w u) a))) ht
    have hzero : ν t * (finitePortCount (w t) a : ℝ) = 0 :=
      le_antisymm hterm (mul_nonneg (hν t) (Nat.cast_nonneg _))
    obtain hv | hz := mul_eq_zero.mp hzero
    · simp [typedCeil,hv]
    · exact (hc (Nat.cast_eq_zero.mp hz)).elim

variable {Y : Type} [Fintype Y] [Nonempty Y]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- With the literal clause ceilings and the actual balancing deficits,
a projected colour of zero true mass occurs on neither side at any N. -/
theorem actualRounded_zeroColour_absent
    (d D N : ℕ) {φ : LiteralEdgeReport d → Y} (hφ : Measurable φ) (a : Bool × Y)
    (ha : realRightSlots (actualClWordRates d φ)
      (fun w a => finitePortCount (exactClauseWord w) a) a = 0) :
    IsEmpty {q : CountedWordPorts (typedCeil N (actualClWordRates d φ)) exactClauseWord //
      countedWordPortColour (typedCeil N (actualClWordRates d φ)) exactClauseWord q = a} ∧
    IsEmpty {q : CountedWordPorts (actualVariableRoundedRows d D N φ)
        (actualVariableRowsWithDeficit D) //
      countedWordPortColour (actualVariableRoundedRows d D N φ)
        (actualVariableRowsWithDeficit D) q = a} := by
  have hC := ceil_zeroColour_sum exactClauseWord (actualClWordRates d φ)
    (fun _ => ENNReal.toReal_nonneg) a ha N
  have hV := roundedWordRates_balance N (fun w : actualVarWordType Y D => w.val)
    exactClauseWord (actualVarWordRates d D φ) (actualClWordRates d φ)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (actualFiniteProjectedRates_balance d D hφ) a
  rw [hC] at hV
  constructor
  · apply Fintype.card_eq_zero_iff.mp
    rw [← Nat.card_eq_fintype_card, countedWordPortColour_count]
    exact hC
  · apply Fintype.card_eq_zero_iff.mp
    rw [← Nat.card_eq_fintype_card, countedWordPortColour_count]
    exact hV.symm

end ColourSupport

/-- A fixed list of exact marked cylinder steps: multiply their ideal
one-step probabilities along this prescribed valid branch. This
composes deterministic law calculations, not independent physical draws. -/
theorem finiteMarkedCylinder_tendsto {I : Type} [Fintype I]
    (p : I → ℕ → ℝ) (q : I → ℝ)
    (h : ∀ i, Tendsto (p i) atTop (𝓝 (q i))) :
    Tendsto (fun N : ℕ => ∏ i, p i N) atTop (𝓝 (∏ i, q i)) :=
  tendsto_finsetProd _ (fun i _ => h i)

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.average_retainedColourRead_eq
#print axioms Response.SATModel.CensusReturn.actualRoundedVariableColourRead_tendsto
#print axioms Response.SATModel.CensusReturn.actualRoundedClauseColourRead_tendsto
