module

public import TrueFourCycleMarginalGateLaw
public import TrueFourCycleDirectMixedNuisanceUnion
public import TrueFourCycleDirectMixedActualUpper
public import TrueFourCycleNonincidentLiteralTimeIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.ChronologicalScan JSP960.BookPrivateCavity
open MeasureTheory Set Filter
noncomputable section
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- The exact mixed integrand of the existing physical one-gate identity
is the actual survival conjunction (e at terminal 1, f and d at s).
The e condition at s follows from deletion monotonicity of the common
actual schedule and costs no independent fourth factor. -/
theorem direct_mixed_gate_mean_eq_three_physical
    (S : Finset Offer) (T : Offer) (g : Graph) (e f d : Edge) (s : ℝ) (hs : s≤1)
    (hEdges : T.edges.toFinset=({e,f,d}:Finset Edge)) :
    let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    rawGateMixedMean S T g e 1 s =
      (μ {x : S→ℝ | e∈(scan g (openedOrder S.toList (rosterClock S x) 1)).1 ∧
        f∈(scan g (openedOrder S.toList (rosterClock S x) s)).1 ∧
        d∈(scan g (openedOrder S.toList (rosterClock S x) s)).1}).toReal := by
  classical
  intro μ
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let K : Set (S→ℝ) := {x | e∈(scan g (openedOrder S.toList (rosterClock S x) 1)).1 ∧
        f∈(scan g (openedOrder S.toList (rosterClock S x) s)).1 ∧
        d∈(scan g (openedOrder S.toList (rosterClock S x) s)).1}
  have hP (u : Offer) : Measurable fun x : S→ℝ=>rosterClock S x u := by
    by_cases h : u∈S
    · simpa [rosterClock,h] using (measurable_pi_apply (⟨u,h⟩:S))
    · simp [rosterClock,h]
  have hMo (r : ℝ) (e' : Edge) : MeasurableSet
      {x : S→ℝ | e'∈(scan g (openedOrder S.toList (rosterClock S x) r)).1} :=
    (opened_order_measurable_fibers S.toList (rosterClock S) hP r).event
      (fun ls=>e'∈(scan g ls).1)
  have hK : MeasurableSet K := (hMo 1 e).inter ((hMo s f).inter (hMo s d))
  have hAE : ∀ᵐ x ∂μ,
      offMixedSurvival S.toList (rosterClock S x) T g e 1 s =
        K.indicator (fun _=>1) x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=S) clockMeasure,
      iid_clock_avoid_fixed_time_ae (I:=S) s] with x hI hTie
    let p := rosterClock S x
    have hInj : Set.InjOn p {u | u∈S.toList} := by
      intro u hu v hv he
      have hu' := Finset.mem_toList.mp hu
      have hv' := Finset.mem_toList.mp hv
      exact congrArg Subtype.val (hI (by simpa only [p,rosterClock,dite_eq_left hu',dite_eq_left hv'] using he))
    let on := openedOrder S.toList p 1
    let pre := openedOrder S.toList p s
    have hCut : beforeClock p on s=pre := by
      change prior p s on=pre
      apply strict_prior_eq_physical_masked_order on S.toList p p s
        (openedOrder_nodup (Finset.nodup_toList _) p 1) (Finset.nodup_toList _)
        (openedOrder_sorted (Finset.nodup_toList S) p hInj 1) hInj (fun _ _=>rfl)
      intro u
      rw [mem_openedOrder]
      constructor
      · exact fun h=>⟨h.1.1,h.2.le⟩
      · intro h
        refine ⟨⟨h.1,h.2.trans hs⟩,lt_of_le_of_ne h.2 ?_⟩
        have hU := Finset.mem_toList.mp h.1
        simpa only [p,rosterClock,dite_eq_left hU] using hTie ⟨u,hU⟩
    have hBefore : e∈(scan g on).1→e∈(scan g pre).1 := by
      intro h
      have hEq := openedOrder_prefix (Finset.nodup_toList S) p hInj hs
      unfold on at h
      rw [hEq,scan_append] at h
      exact mem_of_mem_scan _ _ h
    have hEdge : Eligible (scan g pre).1 T ↔
        e∈(scan g pre).1 ∧ f∈(scan g pre).1 ∧ d∈(scan g pre).1 := by
      rw [eligible_iff_edges]
      constructor
      · intro h
        exact ⟨h _ (by apply List.mem_toFinset.mp; rw [hEdges]; simp),
          h _ (by apply List.mem_toFinset.mp; rw [hEdges]; simp),
          h _ (by apply List.mem_toFinset.mp; rw [hEdges]; simp)⟩
      · intro h u hu
        have hu' := List.mem_toFinset.mpr hu
        rw [hEdges] at hu'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu'
        rcases hu' with rfl|rfl|rfl
        · exact h.1
        · exact h.2.1
        · exact h.2.2
    unfold offMixedSurvival
    dsimp only
    change pind (e∈(scan g on).1 ∧ Eligible (scan g (beforeClock p on s)).1 T)=_
    rw [hCut,hEdge]
    by_cases h : x∈K
    · have hh : e∈(scan g on).1 ∧ f∈(scan g pre).1 ∧ d∈(scan g pre).1 := h
      rw [Set.indicator_of_mem h]
      simp [pind,hh.1,hBefore hh.1,hh.2.1,hh.2.2]
    · rw [Set.indicator_of_notMem h]
      have hh : ¬(e∈(scan g on).1 ∧ e∈(scan g pre).1 ∧
          f∈(scan g pre).1 ∧ d∈(scan g pre).1) :=
        fun H=>h ⟨H.1,H.2.2.1,H.2.2.2⟩
      simp only [pind,ite_eq_right hh]
  unfold rawGateMixedMean
  rw [integral_congr_ae hAE,integral_indicator hK]
  simp [Measure.real,μ,K]

end
end JSP960.TrueFourCycle
