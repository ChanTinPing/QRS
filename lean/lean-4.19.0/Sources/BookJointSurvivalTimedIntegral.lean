module

public import BookJointSurvivalWeightedClock
public import Mathlib.MeasureTheory.Group.Arithmetic
@[expose] public section

/-!
Integrating pinned core values only after a pointwise first-read
comparison. Actual conforming probabilities may interact with the
fixed raw times; no independence between the real completed checks
is asserted.
-/

namespace JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators ENNReal

theorem withDensity_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measure.map e (μ.withDensity f) = (Measure.map e μ).withDensity (f ∘ e.symm) := by
  ext A hA
  rw [e.map_apply,withDensity_apply f (hA.preimage e.measurable),withDensity_apply _ hA,
    Measure.restrict_map e.measurable hA,lintegral_map (hf.comp e.symm.measurable) e.measurable]
  congr 1
  funext x
  simp

/-- Independent time weights can be applied coordinatewise, including
for different finite types of coordinates. -/
theorem pi_fin_withDensity {n : ℕ} (X : Fin n → Type*)
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin n) → Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : (i : Fin n) → X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hfin : ∀ i, (∫⁻ x, f i x ∂μ i) ≠ ⊤) :
    (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) =
      Measure.pi (fun i => (μ i).withDensity (f i)) := by
  classical
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
    change (Measure.pi μ).withDensity 1 = _
    rw [withDensity_one]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let : ∀ i, IsFiniteMeasure ((μ i).withDensity (f i)) := fun i =>
      isFiniteMeasure_withDensity (hfin i)
    let : ∀ i, SigmaFinite ((μ i).withDensity (f i)) := fun i => inferInstance
    let e := MeasurableEquiv.piFinSuccAbove X 0
    let tailμ := fun j => μ ((0 : Fin (n+1)).succAbove j)
    let tailf := fun j => f ((0 : Fin (n+1)).succAbove j)
    let fw := fun x : (j : Fin (n+1)) → X j => ∏ j, f j (x j)
    let tw := fun x : (j : Fin n) → X ((0 : Fin (n+1)).succAbove j) => ∏ j, tailf j (x j)
    have hFw : Measurable fw :=
      Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
    have hTw : Measurable tw :=
      Finset.measurable_prod _ (fun i _ => (hf _).comp (measurable_pi_apply i))
    have hTail : (Measure.pi tailμ).withDensity tw =
        Measure.pi (fun i => (tailμ i).withDensity (tailf i)) :=
      ih (fun i => X ((0 : Fin (n+1)).succAbove i)) tailμ tailf (fun i => hf _) (fun i => hfin _)
    have hBase := measurePreserving_piFinSuccAbove μ (0 : Fin (n+1))
    have hDens := measurePreserving_piFinSuccAbove (fun i => (μ i).withDensity (f i))
      (0 : Fin (n+1))
    have hW : fw ∘ e.symm = fun y => f 0 y.1 * tw y.2 := by
      funext y
      rcases y with ⟨x,z⟩
      change (∏ j, f j (e.symm (x,z) j)) = f 0 x * ∏ j, tailf j (z j)
      rw [(0 : Fin (n+1)).prod_univ_succAbove]
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Equiv.coe_fn_mk,tailf,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    have hMap : Measure.map e ((Measure.pi μ).withDensity fw) =
        Measure.map e (Measure.pi (fun i => (μ i).withDensity (f i))) := by
      rw [withDensity_map_equiv e _ hFw,hBase.map_eq,hDens.map_eq,hW,←prod_withDensity (hf 0) hTw,hTail]
    simpa only [e.map_symm_map] using congrArg (Measure.map e.symm) hMap

/-- The conforming cutoff-vs-side comparison is applied on fixed core
values and then integrated against the actual core clock law, not the
conditional law of the entire conforming transcript. -/
theorem pinned_sections_weighted_upper {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {F : Set (X × Y)} (hF : MeasurableSet F)
    {C : Set X} (hC : MeasurableSet C) (w : X → ℝ≥0∞) (hw : Measurable w) (β : ℝ≥0∞)
    (hOutside : ∀ x ∉ C, Prod.mk x ⁻¹' F = ∅)
    (hFixed : ∀ x ∈ C, ν (Prod.mk x ⁻¹' F) ≤ β * w x) :
    (μ.prod ν) F ≤ β * (μ.withDensity w) C := by
  classical
  rw [Measure.prod_apply hF,withDensity_apply _ hC]
  calc
    _ ≤ ∫⁻ x, C.indicator (fun x => β*w x) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ C
      · rw [Set.indicator_of_mem hx]
        exact hFixed x hx
      · rw [Set.indicator_of_notMem hx]
        change ν (Prod.mk x ⁻¹' F) ≤ 0
        rw [hOutside x hx,measure_empty]
    _ = _ := by
      rw [lintegral_indicator hC]
      exact lintegral_const_mul _ hw

/-- If the conditional check bound is β times the one common clock
density per paid birth, the true conforming mass in a full-length
ordered chain is at most β a^m/m!. -/
theorem single_chain_clock_mass {Y : Type*} [MeasurableSpace Y]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [SFinite ν] (m : ℕ) (w : ℝ → ℝ≥0∞)
    (hw : Measurable w) (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    {F : Set ((Fin m → ℝ) × Y)} (hF : MeasurableSet F) (β : ℝ≥0∞)
    (hOutside : ∀ x : Fin m → ℝ, ¬StrictMono x → Prod.mk x ⁻¹' F = ∅)
    (hFixed : ∀ x : Fin m → ℝ, StrictMono x →
      ν (Prod.mk x ⁻¹' F) ≤ β * ∏ i, w (x i)) :
    ((Measure.pi (fun _ : Fin m => μ)).prod ν) F ≤
      β*((∫⁻ t, w t ∂μ)^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let C := {x : Fin m → ℝ | StrictMono x}
  have hC : MeasurableSet C := by
    simpa [C,PriorityClockLaw.chamber] using PriorityClockLaw.measurable_chamber (Equiv.refl (Fin m))
  have hm := pinned_sections_weighted_upper (Measure.pi fun _ : Fin m => μ) ν hF hC
    (fun x => ∏ i,w (x i)) (Finset.measurable_prod _ (fun i _ => hw.comp (measurable_pi_apply i)))
    β hOutside hFixed
  rw [pi_fin_withDensity (fun _ : Fin m => ℝ) (fun _ => μ) (fun _ => w)
    (fun _ => hw) (fun _ => hFin.ne)] at hm
  simpa [C,density_ordered_simplex μ w hPos hFin m] using hm


/-- In a retained skeleton, different chain positions use distinct
physical core clocks. For fixed values of all those clocks the
conditional genuine tests can depend arbitrarily on those values.
After the pointwise domination is proved, the true mass integrates
with exactly one factorial for each chain. -/
theorem multiple_chain_clock_mass {Y : Type*} [MeasurableSpace Y]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [SFinite ν] {J : ℕ} (d : Fin J → ℕ) (w : ℝ → ℝ≥0∞)
    (hw : Measurable w) (hPos : (∫⁻ t, w t ∂μ) ≠ 0) (hFin : (∫⁻ t, w t ∂μ) < ⊤)
    {F : Set (((j : Fin J) → Fin (d j) → ℝ) × Y)} (hF : MeasurableSet F) (β : ℝ≥0∞)
    (hOutside : ∀ x : (j : Fin J) → Fin (d j) → ℝ,
      (¬∀ j, StrictMono (x j)) → Prod.mk x ⁻¹' F = ∅)
    (hFixed : ∀ x : (j : Fin J) → Fin (d j) → ℝ, (∀ j, StrictMono (x j)) →
      ν (Prod.mk x ⁻¹' F) ≤ β * ∏ j, ∏ i, w (x j i)) :
    ((Measure.pi (fun j : Fin J => Measure.pi (fun _ : Fin (d j) => μ))).prod ν) F ≤
      β * ∏ j, (∫⁻ t, w t ∂μ)^(d j) * ((d j).factorial : ℝ≥0∞)⁻¹ := by
  classical
  let X := fun j : Fin J => Fin (d j) → ℝ
  let H := fun j : Fin J => Measure.pi (fun _ : Fin (d j) => μ)
  let W : (j : Fin J) → X j → ℝ≥0∞ := fun j x => ∏ i : Fin (d j), w (x i)
  let A : (j : Fin J) → Set (X j) := fun j => {x | StrictMono x}
  let C : Set ((j : Fin J) → X j) := Set.univ.pi A
  let : ∀ j, IsProbabilityMeasure (H j) := fun j => by
    dsimp [H]
    infer_instance
  let : ∀ j, SigmaFinite (H j) := fun _ => inferInstance
  let : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hFin.ne
  have hA (j : Fin J) : MeasurableSet (A j) := by
    simpa [A,PriorityClockLaw.chamber] using
      PriorityClockLaw.measurable_chamber (Equiv.refl (Fin (d j)))
  have hC := MeasurableSet.univ_pi hA
  have hM (j : Fin J) : Measurable (W j) :=
    Finset.measurable_prod _ (fun i _ => hw.comp (measurable_pi_apply i))
  have hDensity (j : Fin J) : (H j).withDensity (W j) =
      Measure.pi (fun _ : Fin (d j) => μ.withDensity w) :=
    pi_fin_withDensity (fun _ : Fin (d j) => ℝ) (fun _ => μ) (fun _ => w)
      (fun _ => hw) (fun _ => hFin.ne)
  have hFinW (j : Fin J) : (∫⁻ t, W j t ∂H j) ≠ ⊤ := by
    have he := withDensity_apply (μ := H j) (W j) MeasurableSet.univ
    rw [hDensity j,Measure.restrict_univ] at he
    rw [← he]
    exact measure_ne_top _ _
  let : ∀ j, IsFiniteMeasure ((H j).withDensity (W j)) := fun j =>
    isFiniteMeasure_withDensity (hFinW j)
  let : ∀ j, SigmaFinite ((H j).withDensity (W j)) := fun _ => inferInstance
  have hU := pinned_sections_weighted_upper (Measure.pi H) ν hF hC
    (fun x => ∏ j,W j (x j)) (Finset.measurable_prod _ (fun j _ => (hM j).comp (measurable_pi_apply j))) β
    (fun x hx => hOutside x (by simpa [C,A] using hx))
    (fun x hx => hFixed x (by simpa [C,A] using hx))
  rw [pi_fin_withDensity X H W hM hFinW,Measure.pi_pi] at hU
  refine hU.trans_eq ?_
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [hDensity j]
  exact density_ordered_simplex μ w hPos hFin (d j)


end JSP960.BookJointSurvival

