module

public import TrueFourCycleNativeSeedCleanMeasurable
public import TrueFourCycleNativeSeedDirtyMass
@[expose] public section

/-! Genuine cutoff for the signed disabled-triangle brace. The retained
score uses the exact real raw transcript and two Boolean derivatives.
The absolute loss, before cancellation, is bounded by the actual
diagnostic probability. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set Filter
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem measurable_activePassiveBrace {d : ℕ} (i : Fin d)
    (F G H : (Fin d→ℝ)→ℝ) (hf : Measurable F) (hg : Measurable G) (hh : Measurable H) :
    Measurable (activePassiveBrace i F G H) := by
  unfold activePassiveBrace
  exact (leftDiff_measurable i hf).mul
    (((pivotDiff_measurable i hg).mul (hh.comp (hybrid_measurable _))).add
      ((hg.comp (hybrid_measurable _)).mul (pivotDiff_measurable i hh)))

theorem physicalRootFunction_is_bit {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    (g : Graph) (e : Edge) (t : ℝ) (y : Fin d → ℝ) :
    physicalRootFunction label g e t y=0 ∨ physicalRootFunction label g e t y=1 := by
  unfold physicalRootFunction offSurvival pind
  split <;> simp

def actualSixExcess {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta)
    (x : OfferType os×Fin 2→ℝ) : ℕ :=
  let P := actualPresentation Root g os B A.init
  let jobs := actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃
  (extraSnapshot P seed seen (mixedTrace P D jobs)).card

def actualSixClean {Root : Type*} {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta) :
    Set (OfferType os×Fin 2→ℝ) :=
  {x | seedSixRaw os D x ∧ actualSixExcess A x≤1}

theorem measurableSet_actualSixClean {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer}
    {B D n sparsity : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualSixOverflowHost Root g os B D n sparsity seed seen d eta) :
    MeasurableSet (actualSixClean A) := by
  unfold actualSixClean
  rw [Set.setOf_and]
  exact (measurableSet_seedSixRaw os D).inter
    (measurableSet_native_six_excess A.init A.label A.pivot A.a A.b A.c A.t₁ A.t₂ A.t₃ D seed seen (·≤1))

theorem integral_signed_discard_by_outer_mass {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (f : X→ℝ) (hf : Measurable f) (hF : ∀ x, |f x|≤1)
    (clean dirty : Set X) (hClean : MeasurableSet clean)
    (hCover : ∀ᵐ x ∂ν,x∉clean → f x≠0 → x∈dirty) :
    |(∫ x,f x ∂ν)-(∫ x,clean.indicator f x ∂ν)|≤(ν dirty).toReal := by
  classical
  let g := clean.indicator f
  let D := toMeasurable ν dirty
  let target := D.indicator (fun _ => (1:ℝ))
  have hA : Integrable f ν := integrate_bounded_real ν hf 1 hF
  have hg : Integrable g ν := hA.indicator hClean
  have hI : Integrable target ν := (integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable _ _)
  have hPt : ∀ᵐ x ∂ν,|f x-g x|≤target x := by
    filter_upwards [hCover] with x hx
    have hn : 0≤target x := indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases h : x∈clean
    · simpa [g,h] using hn
    · by_cases hz : f x=0
      · simpa [g,h,hz] using hn
      · have hD : x∈D := subset_toMeasurable ν dirty (hx h hz)
        simpa [g,h,target,hD] using hF x
  rw [←integral_sub hA hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hA.sub hg).abs hI hPt).trans_eq ?_)
  unfold target
  rw [integral_indicator (measurableSet_toMeasurable _ _)]
  simp [D,measure_toMeasurable,Measure.real]

set_option maxHeartbeats 1600000 in
theorem native_seed_true_signed_discard {n : ℕ} {all : Finset Offer} {g : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g) (hT : Eligible g T)
    (roots : Fin 3→{e // e∈faceEdges T}) (horizons : Fin 3→ℝ)
    (ht : ∀ j,horizons j≤1)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    let os := seedDisabledCatalog all g T
    let ν : Measure (OfferType os×Fin 2→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let A := nativeSeedSixHost all T hG hT roots horizons pivot hLocal
    let F (j : Fin 3) := physicalRootFunction A.label g (roots j).val (horizons j)
    let f := fun x => activePassiveBrace A.pivot (F 0) (F 1) (F 2) (braceTape A.label x)
    |(∫ x,f x ∂ν)-(∫ x,(actualSixClean A).indicator f x ∂ν)| ≤
      (ν (nativeSeedSixDirty n all g T pivot.val roots horizons)).toReal := by
  intro os ν A F f
  let k := nativeTerminalDepth n
  let e (j : Fin 3) : HostEdge g :=
    ⟨(roots j).val,List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp (roots j).property))⟩
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  have hf : Measurable f := (measurable_activePassiveBrace A.pivot (F 0) (F 1) (F 2)
    (measurable_physicalRootFunction ..) (measurable_physicalRootFunction ..)
    (measurable_physicalRootFunction ..)).comp (braceTape_preserving A.label clockMeasure).measurable
  have hb (x : OfferType os×Fin 2→ℝ) : |f x|≤1 :=
    active_passive_brace_abs_one A.pivot (F 0) (F 1) (F 2) _ (fun y => physicalRootFunction_is_bit A.label g (roots 0).val (horizons 0) y)
      (fun y => physicalRootFunction_is_bit A.label g (roots 1).val (horizons 1) y)
      (fun y => physicalRootFunction_is_bit A.label g (roots 2).val (horizons 2) y)
  refine integral_signed_discard_by_outer_mass ν f hf hb _ _ (measurableSet_actualSixClean A) ?_
  have hNo : ∀ᵐ x ∂ν,∀ (j : Fin 3) (z : OfferType os×Fin 2),x z≠horizons j :=
    Filter.eventually_all.mpr (fun j => Filter.eventually_all.mpr (fun z =>
      Measure.ae_eval_ne (fun _ : OfferType os×Fin 2 => clockMeasure) z (horizons j)))
  filter_upwards [iid_clock_coordinates_unit (I:=OfferType os×Fin 2),hNo] with x hU hNo hBad hx
  classical
  by_cases hRaw : seedSixRaw os k x
  · have hE : 2≤actualSixExcess A x := by
      by_contra! hn
      apply hBad
      change seedSixRaw os k x ∧ actualSixExcess A x≤1
      exact ⟨hRaw,by omega⟩
    have he := native_seed_marked_brace_eq_physical (B:=k) A.init hG.nodup
      (seed_disabled_catalog_nodup all g T) A.label A.pivot e horizons ht x hRaw
      (fun z => (hU z).2) hNo
    change _ = f x at he
    exact true_dirty_six_covers_active_excess hG hT roots horizons pivot hLocal x hE
      (fun h0 => hx (he.symm.trans h0))
  · exact Or.inl hRaw

end
end JSP960.TrueFourCycle

