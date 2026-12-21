module

public import SATEnergyActualPairTieIntegral
@[expose] public section

/-!
# A true fixed soft pair ties with probability tending to zero

Each finite time atom is bounded by the request estimate. The first
endpoint's normalized time atoms sum to at most one, so there is
no factor equal to the number of clock rounds. The no-adoption
atom instead pays the tail of the actual independent proposals.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Finset Response.ER
namespace Response.SATModel.EnergyBridge

theorem actualMeasuredClock_fault_ae (δ : UnitInterval) (k : Fin 3) (L : ℕ) :
    ∀ᵐ p ∂wholeBareLaw,branchFault ((actualMeasuredClock δ k L).record p) = (p 0).val := by
  filter_upwards [actualMeasuredClock_ae δ k L,rawCavityClock_fault δ k L] with p he hf
  rw [he]
  change (((rawCavityClockKernel δ k L) p) {Sum.inl false}).toReal = (p 0).val
  rw [hf,ENNReal.toReal_ofReal (p 0).property.1]

theorem actualPairAtom_budget (δ : UnitInterval) (i j : Fin 3) (h : i≠j) (L : ℕ) (t : Option (Fin L)) :
    (actualRootClockLaw δ (actualClausePairAtom i j L t)).toReal ≤
      (∫ x,(actualMeasuredClock δ i L).quotient t x ∂wholeBareLaw) *
        (∫ y,(actualMeasuredClock δ j L).softAt t y ∂wholeBareLaw) := by
  let a := actualMeasuredClock δ i L
  let b := actualMeasuredClock δ j L
  let f := fun p : BareTriple =>
    (((clauseLegalMeasure p).prod (actualClockLabelLaw δ)) (rawClausePairAtom i j L t)).toReal
  let g := fun p : BareTriple => a.quotient t (tripleBareAt p i)*b.softAt t (tripleBareAt p j)
  have hq := actualPairBare_independent i j h
  have hf : Measurable f := by
    have hmeas := (clauseLegalMeasure.prod (ProbabilityTheory.Kernel.const BareTriple
      (actualClockLabelLaw δ))).measurable_coe (rawClausePairAtom_measurable i j L t)
    simpa only [f,Kernel.prod_apply,Kernel.const_apply] using hmeas.ennreal_toReal
  have hfI : Integrable f clauseBareLaw :=
    NorthRoundState.integrable_unit_variable clauseBareLaw hf (fun p =>
      ⟨ENNReal.toReal_nonneg,by
        change (((clauseLegalMeasure p).prod (actualClockLabelLaw δ)) _).toReal ≤ 1
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by
          rw [ENNReal.ofReal_one,← measure_univ (μ := (clauseLegalMeasure p).prod (actualClockLabelLaw δ))]
          exact measure_mono (Set.subset_univ _))⟩)
  have hg : Measurable g := ((a.measQuotient t).comp (tripleBareAt_measurable i)).mul
    ((b.measWeight (.inr t)).comp (tripleBareAt_measurable j))
  have hgI : Integrable g clauseBareLaw :=
    NorthRoundState.integrable_unit_variable clauseBareLaw hg (fun p => by
      have h₁ := a.quotient_range t (tripleBareAt p i)
      have h₂ := b.simple_range t (tripleBareAt p j)
      exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2⟩)
  have hle : f ≤ᵐ[clauseBareLaw] g := by
    have ha : ∀ᵐ p ∂clauseBareLaw,branchFault (a.record (tripleBareAt p i)) = (tripleBareAt p i 0).val := by
      have hs := actualMeasuredClock_fault_ae δ i L
      fin_cases i
      · exact Measure.quasiMeasurePreserving_fst.ae hs
      · exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hs)
      · exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hs)
    filter_upwards [actualClausePairAtom_conditional δ i j h L t,ha] with p hup hb
    unfold f g MeasuredClock.quotient
    rw [hup,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (mul_nonneg ((a.simple_range t _).1) ((b.simple_range t _).1))
      (sub_pos.mpr (a.belowOne _))
    rw [hb]
    apply sub_le_sub_left
    have h₀ := (p.1 0).property
    have h₁ := (p.2.1 0).property
    have h₂ := (p.2.2 0).property
    fin_cases i
    · exact (mul_le_of_le_one_right (mul_nonneg h₀.1 h₁.1) h₂.2).trans
        (mul_le_of_le_one_right h₀.1 h₁.2)
    · exact (mul_le_of_le_one_right (mul_nonneg h₀.1 h₁.1) h₂.2).trans
        (mul_le_of_le_one_left h₁.1 h₀.2)
    · exact mul_le_of_le_one_left h₂.1 (((mul_le_of_le_one_left h₁.1 h₀.2).trans h₁.2))
  rw [actualClausePairAtom_integral δ i j L t]
  apply (integral_mono_ae hfI hgI hle).trans_eq
  let q := fun z : WholeHalf × WholeHalf => a.quotient t z.1*b.softAt t z.2
  have hm : Measurable q := ((a.measQuotient t).comp measurable_fst).mul
    ((b.measWeight (.inr t)).comp measurable_snd)
  calc
    (∫ p,g p ∂clauseBareLaw) = ∫ p,q p ∂wholeBareLaw.prod wholeBareLaw := by
      rw [← hq.map_eq]
      exact (integral_map hq.measurable.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := integral_prod_mul (a.quotient t) (b.softAt t)

def actualClausePairTie (i j : Fin 3) (L : ℕ) : Set RootClockWorld :=
  ⋃ t : Option (Fin L),actualClausePairAtom i j L t

theorem actualClausePairTie_bound (δ : UnitInterval) (i j : Fin 3) (h : i≠j) (L : ℕ) :
    (actualRootClockLaw δ (actualClausePairTie i j L)).toReal ≤
      δ.val/(1-(97/100:ℝ)) + (1-δ.val)^L := by
  let μ := actualRootClockLaw δ
  let a := actualMeasuredClock δ i L
  let b := actualMeasuredClock δ j L
  have hGt : 0 ≤ δ.val/(1-(97/100:ℝ)) := div_nonneg δ.property.1 (by norm_num)
  have hPt : 0 ≤ (1-δ.val)^L := pow_nonneg (sub_nonneg.mpr δ.property.2) _
  have hFin : ∀ t ∈ Finset.univ,μ (actualClausePairAtom i j L t) ≠ ∞ := fun _ _ => measure_ne_top _ _
  have h₁ : (μ (actualClausePairTie i j L)).toReal ≤
      ∑ t : Option (Fin L),(μ (actualClausePairAtom i j L t)).toReal := by
    unfold actualClausePairTie
    have hle := measure_iUnion_le (μ:=μ) (actualClausePairAtom i j L)
    rw [tsum_fintype] at hle
    have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hFin) hle
    rwa [ENNReal.toReal_sum hFin] at hh
  apply h₁.trans ((sum_le_sum (fun t _ => actualPairAtom_budget δ i j h L t)).trans ?_)
  have hNonneg (t : Option (Fin L)) : 0 ≤ ∫ x,a.quotient t x ∂wholeBareLaw :=
    integral_nonneg (fun x => (a.quotient_range t x).1)
  have hNone : (∫ y,b.softAt none y ∂wholeBareLaw) ≤ 1 :=
    (integral_mono (NorthRoundState.integrable_unit_variable _ (b.measWeight (.inr none))
      (b.simple_range none)) (integrable_const 1) (fun y => (b.simple_range none y).2)).trans_eq (by simp)
  have hSome (t : Fin L) : (∫ y,b.softAt (some t) y ∂wholeBareLaw) ≤ δ.val/(1-(97/100:ℝ)) :=
    actualClock_adoption_atom_mean δ j L t
  rw [Fintype.sum_option]
  change ((∫ x,a.quotient none x ∂wholeBareLaw)*(∫ y,b.softAt none y ∂wholeBareLaw)) +
    (∑ t : Fin L,(∫ x,a.quotient (some t) x ∂wholeBareLaw)*(∫ y,b.softAt (some t) y ∂wholeBareLaw)) ≤ _
  calc
    _ ≤ (1-δ.val)^L + ∑ t : Fin L,(∫ x,a.quotient (some t) x ∂wholeBareLaw)*(δ.val/(1-(97/100:ℝ))) :=
      add_le_add ((mul_le_of_le_one_right (hNonneg none) hNone).trans
        (a.quotient_none_le wholeBareLaw hPt (actualMeasuredClock_tail δ i L)))
        (sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hSome t) (hNonneg (some t))))
    _ ≤ (1-δ.val)^L + δ.val/(1-(97/100:ℝ)) := by
      rw [← sum_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left hGt (a.sum_quotient_some_le wholeBareLaw))
    _ = _ := add_comm _ _

#print axioms actualPairAtom_budget
#print axioms actualClausePairTie_bound
end Response.SATModel.EnergyBridge
