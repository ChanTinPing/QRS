module

public import SATEnergyActualMarkedEdgeRoot
public import SATEnergyCountableReadFiltration
public import SATEnergyBareShapeRead
@[expose] public section

/-!
The actual distinguished rooted-clause port, sampled before any schedule read.
Its nested countable public report retains both warning bits and the two
complete bare halves (the clause half is an ordered pair of bare trees).
No fresh edge is redrawn between depths.
-/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Set Function
namespace Response.SATModel.EnergyBridge

abbrev LiteralEdgeWorld := BareTriple × MarkedTriple
abbrev BareEdgeLevel (n : ℕ) := BareShape n × BareShape n × BareShape n

def literalEdgeBits (w : LiteralEdgeWorld) : Bool×Bool :=
  (rootWarning w.2.1,rootWarning w.2.2.1 && rootWarning w.2.2.2)

theorem literalEdgeBits_measurable : Measurable literalEdgeBits := by
  refine (rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk ?_
  let B : LiteralEdgeWorld→Bool×Bool := fun w=>(rootWarning w.2.2.1,rootWarning w.2.2.2)
  have hB : Measurable B :=
    (rootWarning_measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (measurable_of_finite (fun b : Bool×Bool => b.1 && b.2)).comp hB

def literalEdgeBareRead (n : ℕ) (w : LiteralEdgeWorld) : BareEdgeLevel n :=
  (readBareShape n (w.1.1 n),readBareShape n (w.1.2.1 n),readBareShape n (w.1.2.2 n))

theorem literalEdgeBareRead_measurable (n : ℕ) : Measurable (literalEdgeBareRead n) := by
  let r : WholeHalf→BareShape n := fun p=>readBareShape n (p n)
  have hr : Measurable r := (readBareShape_measurable n).comp (measurable_pi_apply n)
  exact (hr.comp (measurable_fst.comp measurable_fst)).prodMk
    ((hr.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (hr.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))

abbrev LiteralEdgeReport (n : ℕ) := ((i : Fin (n+1)) → BareEdgeLevel i.val) × (Bool×Bool)

def literalEdgeReport (n : ℕ) (w : LiteralEdgeWorld) : LiteralEdgeReport n :=
  (fun i=>literalEdgeBareRead i.val w,literalEdgeBits w)

theorem literalEdgeReport_measurable (n : ℕ) : Measurable (literalEdgeReport n) :=
  (Measurable.of_eval (fun i : Fin (n+1) => literalEdgeBareRead_measurable i.val)).prodMk
    literalEdgeBits_measurable

def projectLiteralEdgeReport {i j : ℕ} (h : i≤j) (r : LiteralEdgeReport j) : LiteralEdgeReport i :=
  (fun k => r.1 (k.castLE (Nat.succ_le_succ h)),r.2)

theorem literalEdgeReport_nested (i j : ℕ) (h : i≤j) :
    ∃ p : LiteralEdgeReport j→LiteralEdgeReport i,literalEdgeReport i=p∘literalEdgeReport j :=
  ⟨projectLiteralEdgeReport h,rfl⟩

theorem literalEdgeReport_L1 (f : LiteralEdgeWorld→ℝ)
    (hf : Integrable f rootedClauseWarningLaw) (hu : ∀ x,‖f x‖≤1) :
    Tendsto (fun n=>eLpNorm ((fun w=>finiteReadMean rootedClauseWarningLaw (literalEdgeReport n) f
      (literalEdgeReport n w))-rootedClauseWarningLaw[f |
      (inferInstance : MeasurableSpace ((k : ℕ)→LiteralEdgeReport k)).comap (fun w k=>literalEdgeReport k w)])
      1 rootedClauseWarningLaw) atTop (𝓝 0) := by
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  exact tendsto_countableReadMean_full literalEdgeReport literalEdgeReport_measurable literalEdgeReport_nested
    rootedClauseWarningLaw f hf hu

def bareEdgeFromLast (i j : ℕ) (h : i≤j) : BareShape j→BareShape i :=
  Classical.choose (coherentBareRead_nested i j h)

theorem bareEdgeFromLast_eq (i j : ℕ) (h : i≤j) (x : WholeHalf) (hx : windowCoherent x) :
    readBareShape i (x i)=bareEdgeFromLast i j h (readBareShape j (x j)) :=
  congrFun (Classical.choose_spec (coherentBareRead_nested i j h)) ⟨x,hx⟩

def literalEdgeReportFromLast (j : ℕ) (r : BareEdgeLevel j × (Bool×Bool)) : LiteralEdgeReport j :=
  (fun k=>
    let f := bareEdgeFromLast k.val j (Nat.le_of_lt_succ k.isLt)
    (f r.1.1,f r.1.2.1,f r.1.2.2),r.2)

theorem literalEdgeReportFromLast_eq (j : ℕ) (w : LiteralEdgeWorld)
    (h₁ : windowCoherent w.1.1) (h₂ : windowCoherent w.1.2.1) (h₃ : windowCoherent w.1.2.2) :
    literalEdgeReport j w = literalEdgeReportFromLast j (literalEdgeBareRead j w,literalEdgeBits w) := by
  apply Prod.ext
  · funext k
    exact Prod.ext (bareEdgeFromLast_eq k.val j (Nat.le_of_lt_succ k.isLt) _ h₁)
      (Prod.ext (bareEdgeFromLast_eq k.val j (Nat.le_of_lt_succ k.isLt) _ h₂) (bareEdgeFromLast_eq k.val j (Nat.le_of_lt_succ k.isLt) _ h₃))
  · rfl

theorem literalEdgeReportFromLast_ae (j : ℕ) :
    ∀ᵐ w ∂rootedClauseWarningLaw,
      literalEdgeReport j w = literalEdgeReportFromLast j (literalEdgeBareRead j w,literalEdgeBits w) := by
  have hh : ∀ᵐ p ∂clauseBareLaw,
      windowCoherent p.1 ∧ windowCoherent p.2.1 ∧ windowCoherent p.2.2 := by
    have hc : ∀ᵐ p ∂(wholeBareLaw.prod wholeBareLaw),windowCoherent p.1 ∧ windowCoherent p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae wholeBareLaw_coherent).and (Measure.quasiMeasurePreserving_snd.ae wholeBareLaw_coherent)
    exact (Measure.quasiMeasurePreserving_fst.ae wholeBareLaw_coherent).and (Measure.quasiMeasurePreserving_snd.ae hc)
  rw [← rootedClauseBare_preserved] at hh
  have hm : MeasurableSet {p : BareTriple |
      windowCoherent p.1 ∧ windowCoherent p.2.1 ∧ windowCoherent p.2.2} :=
    (windowCoherent_measurable.preimage measurable_fst).inter
      ((windowCoherent_measurable.preimage (measurable_fst.comp measurable_snd)).inter
       (windowCoherent_measurable.preimage (measurable_snd.comp measurable_snd)))
  filter_upwards [(ae_map_iff measurable_fst.aemeasurable hm).mp hh] with w hw
  exact literalEdgeReportFromLast_eq j w hw.1 hw.2.1 hw.2.2

#print axioms literalEdgeReport_L1
#print axioms literalEdgeReportFromLast_ae
end Response.SATModel.EnergyBridge
