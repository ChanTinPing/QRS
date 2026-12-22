module

public import TrueFourCycleNativeSimultaneousForcingWiring
public import TrueFourCycleMarginalGateLaw
@[expose] public section

/-! The mixed forcing uses the same iid priorities in all three
factors: two siblings are read at s and the scored output edge
is read at t≥s. Its survival at t supplies its otherwise redundant
survival at s. This comparison erases only the scored physical gate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem triple_before_clock_eq (S : Finset Offer) (c : Offer→ℝ)
    (hc : InjOn c {u | u∈S.toList}) {s t : ℝ} (hst : s≤t)
    (hs : ∀ u∈S.toList,c u≠s) :
    beforeClock c (openedOrder S.toList c t) s = openedOrder S.toList c s := by
  rw [openedOrder_prefix (Finset.nodup_toList _) c hc hst,beforeClock,List.filter_append]
  have hA : ∀ u∈openedOrder S.toList c s,decide (c u<s)=true := by
    intro u hu
    have h := (mem_openedOrder _ _ _ _).mp hu
    exact decide_eq_true (lt_of_le_of_ne h.2 (hs u h.1))
  have hB : ∀ u∈(openedOrder S.toList c t).filter (fun u=>decide (s<c u)),
      ¬decide (c u<s)=true := by
    intro u hu hb
    exact lt_asymm (of_decide_eq_true (List.mem_filter.mp hu).2) (of_decide_eq_true hb)
  rw [List.filter_eq_self.mpr hA,List.filter_eq_nil_iff.mpr hB,List.append_nil]

private theorem triple_requested_late_edge_alive_early (S : Finset Offer) (c : Offer→ℝ)
    (hc : InjOn c {u | u∈S.toList}) (G : Graph) {e : Edge} {s t : ℝ} (hs : s≤t)
    (h : e∈(scan G (openedOrder S.toList c t)).1) :
    e∈(scan G (openedOrder S.toList c s)).1 := by
  rw [openedOrder_prefix (Finset.nodup_toList _) c hc hs,scan_append] at h
  exact mem_of_mem_scan _ _ h

def nativeGateCutoffs (t s : ℝ) : Fin 3→ℝ := ![t,s,s]

def nativeGateRootOrder (T : Offer) (ρ : Equiv.Perm (Fin 3)) :
    Fin 3→{e // e∈faceEdges T} := nativeOrderedTriangleRoot T∘ρ

theorem native_gate_root_order_injective (T : Offer) (ρ : Equiv.Perm (Fin 3)) :
    Function.Injective (nativeGateRootOrder T ρ) :=
  (native_ordered_triangle_root_injective T).comp ρ.injective

private theorem eligible_iff_gate_roots (G : Graph) (T : Offer) (ρ : Equiv.Perm (Fin 3)) :
    Eligible G T↔∀ i,(nativeGateRootOrder T ρ i).val∈G := by
  constructor
  · intro h i
    exact (eligible_iff_edges.mp h) _ (mem_faceEdges.mp (nativeGateRootOrder T ρ i).property)
  · intro h
    have h' (i : Fin 3) : (nativeOrderedTriangleRoot T i).val∈G := by
      simpa only [nativeGateRootOrder,Function.comp_apply,Equiv.apply_symm_apply] using h (ρ.symm i)
    exact ⟨h' 0,h' 1,h' 2⟩

theorem native_raw_mixed_gate_is_three_actual_reads {d : ℕ} (S : Finset Offer)
    (label : Fin d≃S) (G : Graph) (T : Offer) (ρ : Equiv.Perm (Fin 3))
    {s t : ℝ} (hst : s≤t) :
    let e (j : Fin 3) := (nativeGateRootOrder T ρ j).val
    let F (j : Fin 3) := physicalRootFunction label G (e j) (nativeGateCutoffs t s j)
    rawGateMixedMean S T G (e 0) t s=
      rootMean clockMeasure (fun x=>F 0 x*F 1 x*F 2 x) := by
  classical
  intro e F
  let μ : Measure (S→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let U (j : Fin 3) (x : S→ℝ) :=
    offSurvival S.toList (rosterClock S x) G (e j) (nativeGateCutoffs t s j)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hNo : ∀ᵐ x ∂μ,∀ a,x a≠s := by
    rw [ae_all_iff]
    intro a
    exact Measure.ae_eval_ne (fun _ : S=>clockMeasure) a s
  have hX : ∀ᵐ x ∂μ,offMixedSurvival S.toList (rosterClock S x) T G (e 0) t s=
      U 0 x*U 1 x*U 2 x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=S) clockMeasure,hNo] with x hI hn
    let c := rosterClock S x
    have hCI : InjOn c {u | u∈S.toList} := by
      intro a ha b hb hab
      have ha' := Finset.mem_toList.mp ha
      have hb' := Finset.mem_toList.mp hb
      exact congrArg Subtype.val (hI (by simpa only [c,rosterClock,dite_eq_left ha',dite_eq_left hb'] using hab))
    have hCS (a : Offer) (ha : a∈S.toList) : c a≠s := by
      have ha' := Finset.mem_toList.mp ha
      simpa only [c,rosterClock,dite_eq_left ha'] using hn ⟨a,ha'⟩
    have hz (j : Fin 3) (hj : j≠0) : nativeGateCutoffs t s j=s := by
      fin_cases j <;> simp_all [nativeGateCutoffs]
    have h0 : nativeGateCutoffs t s 0=t := rfl
    have hEq : (e 0∈(scan G (openedOrder S.toList c t)).1 ∧
        Eligible (scan G (openedOrder S.toList c s)).1 T) ↔
      (e 0∈(scan G (openedOrder S.toList c t)).1 ∧
        e 1∈(scan G (openedOrder S.toList c s)).1 ∧ e 2∈(scan G (openedOrder S.toList c s)).1) := by
      constructor
      · intro ⟨he,hE⟩
        exact ⟨he,(eligible_iff_gate_roots _ T ρ).mp hE 1,(eligible_iff_gate_roots _ T ρ).mp hE 2⟩
      · intro ⟨he,h1,h2⟩
        refine ⟨he,(eligible_iff_gate_roots _ T ρ).mpr ?_⟩
        intro i
        fin_cases i
        · exact triple_requested_late_edge_alive_early S c hCI G hst he
        · exact h1
        · exact h2
    unfold offMixedSurvival U offSurvival
    change pind (_∧Eligible (scan G (beforeClock c (openedOrder S.toList c t) s)).1 T)=_
    rw [triple_before_clock_eq S c hCI hst hCS,h0,hz 1 (by decide),hz 2 (by decide)]
    rw [show (e 0∈(scan G (openedOrder S.toList c t)).1 ∧
        Eligible (scan G (openedOrder S.toList c s)).1 T)=
      (e 0∈(scan G (openedOrder S.toList c t)).1 ∧
        e 1∈(scan G (openedOrder S.toList c s)).1 ∧ e 2∈(scan G (openedOrder S.toList c s)).1)
      from propext hEq]
    by_cases h0 : e 0∈(scan G (openedOrder S.toList c t)).1 <;>
      by_cases h1 : e 1∈(scan G (openedOrder S.toList c s)).1 <;>
      by_cases h2 : e 2∈(scan G (openedOrder S.toList c s)).1 <;> simp [c,pind,h0,h1,h2]
  unfold rawGateMixedMean rootMean
  rw [integral_congr_ae hX]
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d=>ℝ) label.symm
  have hP : MeasurePreserving E.symm (PriorityClockLaw.clockMeasure (I:=Fin d) clockMeasure) μ :=
    MeasurePreserving.symm E (measurePreserving_piCongrLeft (fun _ : Fin d=>clockMeasure) label.symm)
  exact (hP.integral_comp E.symm.measurableEmbedding (fun x=>U 0 x*U 1 x*U 2 x)).symm

def nativeActualMixedTimeForcing (n : ℕ) (T : Offer) (ρ : Equiv.Perm (Fin 3)) (t s : ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := physicalCompleteGraph n
  let G := host g h
  let L := liveProposals (physicalCompleteOffers n) G
  let e (j : Fin 3) := (nativeGateRootOrder T ρ j).val
  if traceGood (nativeC4Strong n) 0 g h ∧ Eligible G T then
    rawGateMixedMean (L.erase T) T G (e 0) t s-
      rawResourceMarginal (L.erase T) G (e 0) t*
      rawResourceMarginal (L.erase T) G (e 1) s*
      rawResourceMarginal (L.erase T) G (e 2) s
  else 0

theorem native_actual_mixed_time_forcing_is_connected (n : ℕ) (T : Offer)
    (ρ : Equiv.Perm (Fin 3)) {s t : ℝ} (hst : s≤t)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeActualMixedTimeForcing n T ρ t s h=
      nativeDisabledConnectedAtPrefix n T (nativeGateRootOrder T ρ) (nativeGateCutoffs t s) h := by
  classical
  unfold nativeActualMixedTimeForcing nativeDisabledConnectedAtPrefix
  dsimp only
  split
  next _ =>
    let G := host (physicalCompleteGraph n) h
    let L := liveProposals (physicalCompleteOffers n) G
    let e (j : Fin 3) := (nativeGateRootOrder T ρ j).val
    have hh (S : Finset Offer) (hS : S=L.erase T) :
        rawGateMixedMean (L.erase T) T G (e 0) t s-
          rawResourceMarginal (L.erase T) G (e 0) t*
          rawResourceMarginal (L.erase T) G (e 1) s*
          rawResourceMarginal (L.erase T) G (e 2) s=
        let label : Fin (Fintype.card S)≃S := (Fintype.equivFin _).symm
        let F (j : Fin 3) := physicalRootFunction label G (e j) (nativeGateCutoffs t s j)
        rootTripleConnected clockMeasure (F 0) (F 1) (F 2) := by
      subst S
      dsimp only
      rw [native_raw_mixed_gate_is_three_actual_reads _ (Fintype.equivFin _).symm G T ρ hst]
      unfold rootTripleConnected
      rw [physicalRootFunction_mean,physicalRootFunction_mean,physicalRootFunction_mean]
      rfl
    exact hh _ (native_seed_disabled_finset_eq_erase _ _ _)
  next _ => rfl

end
end JSP960.TrueFourCycle
