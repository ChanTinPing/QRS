module

public import TrueFourCycleRestorationClocks
@[expose] public section

/-! A shared true chord lifetime gives the square in the two-gate
intervention.  This is a conditional identity on the actual exposed
ordinary path, not an unconditional factorization of edge survival. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : BEq Edge := instBEqOfDecidableEq

private theorem beforeClock_isPrefix (clock : Offer → ℝ)
    (L : List Offer) (hs : L.Pairwise (fun u v => clock u < clock v)) (a : ℝ) :
    (beforeClock clock L a).IsPrefix L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons U L ih =>
    have hS := List.pairwise_cons.mp hs
    by_cases ht : clock U < a
    · obtain ⟨r,hr⟩ := ih hS.2
      refine ⟨r,?_⟩
      simp only [beforeClock,List.filter_cons,ht,decide_true,ite_true,List.cons_append]
      have hr' : List.filter (fun u => decide (clock u < a)) L ++ r = L := hr
      rw [hr']
    · have hF : beforeClock clock L a = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro u hu hu'
        exact ht ((hS.1 u hu).trans (of_decide_eq_true hu'))
      refine ⟨U :: L,?_⟩
      simp [beforeClock,ht,show List.filter (fun u => decide (clock u < a)) L = [] from hF]

def rawChordLifetime (μ : Measure ℝ) (g : Graph) (clock : Offer → ℝ)
    (ordinary : List Offer) (chord : Edge) (t : ℝ) : ℝ :=
  (μ {a | a ≤ t ∧ chord ∈ (scan g (beforeClock clock ordinary a)).1}).toReal

/-- A gate on two protected rim edges survives its test exactly when
its raw clock misses the one hidden chord's eligible-time interval. -/
theorem safe_clock_eq_chord_complement (g : Graph) (clock : Offer → ℝ)
    (ordinary : List Offer) (hs : ordinary.Pairwise (fun u v => clock u < clock v))
    (target : List Edge) (hRim : ∀ e ∈ target, e ∈ (scan g ordinary).1)
    (T : Offer) (chord : Edge) (hChord : chord ∈ T.edges)
    (hRest : ∀ e ∈ T.edges, e ≠ chord → e ∈ target) (t : ℝ) :
    safeClockSet g clock ordinary t T =
      {a | a ≤ t ∧ chord ∈ (scan g (beforeClock clock ordinary a)).1}ᶜ := by
  ext a
  have hInit (e : Edge) (he : e ∈ target) :
      e ∈ (scan g (beforeClock clock ordinary a)).1 := by
    obtain ⟨r,hr⟩ := beforeClock_isPrefix clock ordinary hs a
    have H := hRim e he
    rw [← hr,scan_append_graph] at H
    exact mem_of_mem_scan _ _ H
  have hEq : Eligible (scan g (beforeClock clock ordinary a)).1 T ↔
      chord ∈ (scan g (beforeClock clock ordinary a)).1 := by
    refine ⟨fun h => eligible_iff_edges.mp h chord hChord,fun h => eligible_iff_edges.mpr ?_⟩
    intro e he
    by_cases hne : e = chord
    · exact hne ▸ h
    · exact hInit e (hRest e he hne)
  simp only [safeClockSet,mem_ofPred_eq,mem_compl_iff,hEq,not_and_or,not_le]

theorem safeClockSet_mass_shared_chord (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Graph) (clock : Offer → ℝ) (ordinary : List Offer)
    (hs : ordinary.Pairwise (fun u v => clock u < clock v))
    (target : List Edge) (hRim : ∀ e ∈ target, e ∈ (scan g ordinary).1)
    (T : Offer) (chord : Edge) (hChord : chord ∈ T.edges)
    (hRest : ∀ e ∈ T.edges, e ≠ chord → e ∈ target) (t : ℝ) :
    (μ (safeClockSet g clock ordinary t T)).toReal =
      1 - rawChordLifetime μ g clock ordinary chord t := by
  rw [safe_clock_eq_chord_complement g clock ordinary hs target hRim T chord hChord hRest t]
  let B : Set ℝ := {a | a ≤ t ∧ chord ∈ (scan g (beforeClock clock ordinary a)).1}
  have hB : MeasurableSet B :=
    measurableSet_Iic.inter (measurable_beforeClock_test _ _ (fun L => chord ∈ (scan g L).1))
  have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ:=μ) hB)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),measure_univ,ENNReal.toReal_one] at h
  change (μ Bᶜ).toReal = 1 - (μ B).toReal
  linarith

/-- The single-chord positive survival factor for any finite cohort of
restored gates. In particular the same off-world lifetime is used in
both factors when there are two gates. -/
theorem actual_rim_restore_shared_chord {J : Type*} [Fintype J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : List Offer) (off : Offer → Bool) (target : List Edge) (g : Graph)
    (hg : g.Nodup) (hR : R.Nodup)
    (hTouch : ∀ T ∈ R, off T = true → ∃ e ∈ target, e ∈ T.edges)
    (label : J → Offer)
    (hLabels : ∀ T, (T ∈ R ∧ off T = true) ↔ ∃ j, label j = T)
    (chord : Edge) (hChord : ∀ j, chord ∈ (label j).edges)
    (hRest : ∀ j e, e ∈ (label j).edges → e ≠ chord → e ∈ target)
    (c₀ : Offer → ℝ) (c : (J → ℝ) → Offer → ℝ) (t : ℝ)
    (hFixed : InjOn c₀ {u | u ∈ R.filter (fun v => !off v)})
    (hOrd : ∀ x u, u ∈ R → off u = false → c x u = c₀ u)
    (hLabelClock : ∀ x j, c x (label j) = x j)
    (hTies : ∀ᵐ x ∂(PriorityClockLaw.clockMeasure μ), InjOn (c x) {u | u ∈ R}) :
    let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
    (PriorityClockLaw.clockMeasure μ
      {x | ∀ e ∈ target, e ∈ (scan g (openedOrder R (c x) t)).1}).toReal =
      pind (∀ e ∈ target, e ∈ (scan g ordinary).1) *
        (1 - rawChordLifetime μ g c₀ ordinary chord t)^Fintype.card J := by
  dsimp only
  rw [actual_rim_restore_product μ R off target g hg hR hTouch label hLabels c₀ c t
    hOrd hLabelClock hTies]
  let ordinary := openedOrder (R.filter (fun u => !off u)) c₀ t
  change (if (∀ e ∈ target, e ∈ (scan g ordinary).1) then
    ∏ j, μ (safeClockSet g c₀ ordinary t (label j)) else 0).toReal =
      pind (∀ e ∈ target, e ∈ (scan g ordinary).1) *
        (1 - rawChordLifetime μ g c₀ ordinary chord t) ^ Fintype.card J
  by_cases h : ∀ e ∈ target, e ∈ (scan g ordinary).1
  · rw [ite_eq_left h,show pind (∀ e ∈ target, e ∈ (scan g ordinary).1) = 1 by
      unfold pind; exact ite_eq_left h,one_mul,ENNReal.toReal_prod]
    have hs := openedOrder_sorted (hR.filter (fun u => !off u)) c₀ hFixed t
    have hm (j : J) := safeClockSet_mass_shared_chord μ g c₀ ordinary hs target h
      (label j) chord (hChord j) (hRest j) t
    simp_rw [hm,Finset.prod_const,Finset.card_univ]
  · rw [ite_eq_right h, show pind (∀ e ∈ target, e ∈ (scan g ordinary).1) = 0 by
      unfold pind; exact ite_eq_right h,zero_mul,ENNReal.toReal_zero]

/-- The finite-difference identity for the genuine shared-lifetime
intervention, after applying the protection law to a common off history. -/
theorem shared_chord_second_difference (I L : ℝ) :
    I*(1-L)^2 - I*(1-L) - I*(1-L) + I = I*L^2 := by ring

theorem shared_chord_first_difference (I L : ℝ) :
    I*(1-L) - I = -I*L := by ring

end
end JSP960.TrueFourCycle
