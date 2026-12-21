module

public import SATEnergyActualMeasuredClock
public import SATEnergyActualMirrorRequest
public import SATEnergyMeasuredTieBudget
@[expose] public section

/-!
# The actual clock process has the measured soft-tie bound

At a finite adoption time there must be at least one current request
while the variable is still soft and unset. We transfer the earlier
.97 two-direction estimates to those actual time atoms, then apply
the exact legal-clause tie inequality to the three actual clock laws.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Response.ER Response.ER.Probe Finset
namespace Response.SATModel.EnergyBridge

theorem rootRequest_frozen (w : RootClockWorld) (i : Fin 3)
    {a b t : ℕ} (hab : a ≤ b) (ht : t<a) (d : Bool) :
    trueCavityReq w (actualClockHistory w b) none i t d =
      trueCavityReq w (actualClockHistory w a) none i t d := by
  apply propext
  rw [rootRequest_split_direction,rootRequest_split_direction]
  simp_rw [actualClockHistory_frozen w a b hab _ t ht]

theorem actualClock_adoption_atom_cover (i : Fin 3) (L : ℕ) (t : Fin L) :
    (isolatedStatus i L ∘ buildIsolatedHalf) ⁻¹' ({Sum.inr (some t)} : Set (ClockStatus (Fin L))) ⊆
      actualAskEvent i t.val false ∪ actualAskEvent i t.val true := by
  intro x hx
  let X := buildIsolatedHalf x
  let w := inputClockWorld i x
  let p := trueCavityReq w (actualClockHistory w L) none i
  have hs : isolatedStatus i L X = .inr (some t) := hx
  have hS : isolatedHard i X = none := (isolatedStatus_isSoft i L X).mp ⟨some t,hs⟩
  have hF : firstClock L p = t.val := by
    unfold isolatedStatus at hs
    rw [hS] at hs
    change (if h : isolatedClock i L X < L then Sum.inr (some ⟨_,h⟩) else Sum.inr none) =
      (Sum.inr (some t) : ClockStatus (Fin L)) at hs
    by_cases ha : isolatedClock i L X < L
    · rw [dite_eq_left ha] at hs
      exact congrArg Fin.val (Option.some.inj (Sum.inr.inj hs))
    · rw [dite_eq_right ha] at hs
      cases hs
  have hU : isolatedClock i t.val X = t.val := by
    have h := firstClock_congr_prefix t.val
      (p := trueCavityReq w (actualClockHistory w t.val) none i) (q := p) (fun r hr b =>
        (rootRequest_frozen w i t.isLt.le hr b).symm)
    change firstClock t.val (trueCavityReq w (actualClockHistory w t.val) none i) = t.val
    rw [h,firstClock_cap t.isLt.le,hF,min_self]
  have hV : x ∈ actualVacancyEvent i t.val := by
    refine ⟨?_,hU⟩
    exact (isolatedHard_matches i x).trans hS
  have hr : HasRequest p t.val := by
    have hh : firstClock L p < L := hF.symm ▸ t.isLt
    exact hF ▸ firstClock_requests hh
  obtain h | h := hr
  · exact Or.inl ⟨hV,(rootRequest_frozen w i (Nat.succ_le_of_lt t.isLt) (Nat.lt_succ_self _) false).mp h⟩
  · exact Or.inr ⟨hV,(rootRequest_frozen w i (Nat.succ_le_of_lt t.isLt) (Nat.lt_succ_self _) true).mp h⟩

theorem actualClock_adoption_atom_raw (δ : UnitInterval) (i : Fin 3) (L : ℕ) (t : Fin L) (p : WholeHalf) :
    (branchRawClock δ i L p).w (.inr (some t)) ≤
      rawRootAsk δ i t.val false p+rawRootAsk δ i t.val true p := by
  let μ := (physicalRoundInput δ) p
  let e : ClockStatus (Fin L) := .inr (some t)
  have hm : Measurable (isolatedStatus i L ∘ buildIsolatedHalf) :=
    (isolatedStatus_measurable i L).comp buildIsolatedHalf_measurable
  change (((rawCavityClockKernel δ i L) p) {e}).toReal ≤ _
  have hE : ((rawCavityClockKernel δ i L) p) {e} =
      μ ((isolatedStatus i L ∘ buildIsolatedHalf) ⁻¹' {e}) := by
    unfold rawCavityClockKernel
    rw [Kernel.map_apply _ hm,Measure.map_apply hm (measurableSet_singleton _)]
    rfl
  rw [hE]
  have hLe : μ ((isolatedStatus i L ∘ buildIsolatedHalf) ⁻¹' {e}) ≤
      μ (actualAskEvent i t.val false)+μ (actualAskEvent i t.val true) :=
    (measure_mono (actualClock_adoption_atom_cover i L t)).trans (measure_union_le _ _)
  have hf : μ (actualAskEvent i t.val false) ≠ ∞ := measure_ne_top _ _
  have ht : μ (actualAskEvent i t.val true) ≠ ∞ := measure_ne_top _ _
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,ht⟩) hLe
  rw [ENNReal.toReal_add hf ht] at h
  exact h

theorem actualClock_adoption_atom_mean (δ : UnitInterval) (i : Fin 3) (L : ℕ) (t : Fin L) :
    (∫ p,(actualMeasuredClock δ i L).softAt (some t) p ∂wholeBareLaw) ≤ δ.val/(1-(97/100:ℝ)) := by
  let T := actualNorthRound δ i t.val
  let G := actualNorthAsk δ i t.val
  have hI (b : Bool) : Integrable (G b) wholeBareLaw := NorthRoundState.integrable_unit_variable wholeBareLaw
    (actualNorthAsk_measurable δ i t.val b) (fun p => ⟨(actualNorthAsk_range δ i t.val b p).1,
      (actualNorthAsk_range δ i t.val b p).2.trans (T.C_range p).2⟩)
  have hM (b : Bool) :
      (∫ p,G b p ∂wholeBareLaw) ≤ δ.val/(2*(1-(97/100:ℝ))) := by
    have h : G b =ᵐ[wholeBareLaw] rawRootAsk δ i t.val b := by
      filter_upwards [validRoundEnv_ae δ i] with p hp
      exact ite_eq_left hp
    rw [integral_congr_ae h]
    exact actualNorthDirection_measured δ i t.val b
  have hB : ∀ᵐ p ∂wholeBareLaw,(actualMeasuredClock δ i L).softAt (some t) p ≤ G false p+G true p := by
    filter_upwards [actualMeasuredClock_ae δ i L,validRoundEnv_ae δ i] with p hp hv
    change ((actualMeasuredClock δ i L).record p).w _ ≤ G false p+G true p
    rw [hp]
    change _ ≤ (if validRoundEnv δ i p then _ else _)+(if validRoundEnv δ i p then _ else _)
    rw [ite_eq_left hv,ite_eq_left hv]
    exact actualClock_adoption_atom_raw δ i L t p
  have hS := NorthRoundState.integrable_unit_variable wholeBareLaw
    ((actualMeasuredClock δ i L).measWeight (.inr (some t)))
    ((actualMeasuredClock δ i L).simple_range (some t))
  calc
    _ ≤ ∫ p,G false p+G true p ∂wholeBareLaw := integral_mono_ae hS ((hI false).add (hI true)) hB
    _ = (∫ p,G false p ∂wholeBareLaw)+(∫ p,G true p ∂wholeBareLaw) := integral_add (hI false) (hI true)
    _ ≤ _ := (add_le_add (hM false) (hM true)).trans_eq (by ring)

#print axioms actualClock_adoption_atom_cover
#print axioms actualClock_adoption_atom_mean
end Response.SATModel.EnergyBridge
