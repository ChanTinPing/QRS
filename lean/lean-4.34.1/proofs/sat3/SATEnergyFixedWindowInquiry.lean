module

public import SATEnergyFixedWindowVisible
@[expose] public section

/-! The two branch experiments query one marked edge. Each reads the
actual attached tree, never a resampled copy. After averaging out just
the private rank/slot seeds their bills use a single sigma field. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set
set_option Elab.async false
set_option maxHeartbeats 420000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest
abbrev PairSeed := Sibs × Stack × Stack
def pairSeed : Measure PairSeed := sibLaw.prod (stack.prod stack)
instance : IsProbabilityMeasure pairSeed := by unfold pairSeed; infer_instance

def askV (t : Cyl) (s : Bool) (w : LiteralEdgeWorld) :=
  integralVar t (s,(literalEdgeBits w).2,w.1.1,w.2.1)
def plant (s : Bool) (w : LiteralEdgeWorld) (z : PairSeed) : Pair :=
  (s,rootWarning w.2.1,z.1,
    (graft (false,false,w.1.2.1,w.2.2.1) z.2.1).2.2,
    (graft (false,false,w.1.2.2,w.2.2.2) z.2.2).2.2)
def testPair (t : Cyl) (y : Pair) : ℝ := if (accept t).2 y then 1 else 0
def askC (t : Cyl) (s : Bool) (w : LiteralEdgeWorld) :=
  ∫ z, testPair t (plant s w z) ∂pairSeed

theorem askV_m (t : Cyl) (s : Bool) : Measurable (askV t s) :=
  (intVar_m t).comp (measurable_const.prodMk
    ((measurable_snd.comp literalEdgeBits_measurable).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
theorem plant_m (s : Bool) : Measurable (Function.uncurry (plant s)) := by
  unfold Function.uncurry plant graft
  have h := rootWarning_measurable
  fun_prop
theorem testPair_m (t : Cyl) : Measurable (testPair t) :=
  Measurable.ite (event_m t).2.setOf measurable_const measurable_const
theorem askC_m (t : Cyl) (s : Bool) : Measurable (askC t s) :=
  ((testPair_m t).comp (plant_m s)).stronglyMeasurable.integral_prod_right'.measurable
theorem askV_b (t : Cyl) (s : Bool) (w : LiteralEdgeWorld) :
    askV t s w ∈ Set.Icc (0:ℝ) 1 := intVar_b _ _
theorem testPair_b (t : Cyl) (y : Pair) : testPair t y ∈ Set.Icc (0:ℝ) 1 := by
  unfold testPair; split <;> simp
theorem askC_b (t : Cyl) (s : Bool) (w : LiteralEdgeWorld) :
    askC t s w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (testPair_b _ _).1),?_⟩
  have h : Measurable (fun z => testPair t (plant s w z)) :=
    ((testPair_m t).comp (plant_m s)).comp (measurable_const.prodMk measurable_id)
  have hu := integral_mono (bounded (ν:=pairSeed) h (fun z => testPair_b _ _))
    (integrable_const (1:ℝ)) (fun z => (testPair_b _ _).2)
  simpa [askC] using hu

def Billed (f : Bool → LiteralEdgeWorld → ℝ) (g : UnitProbe) : Prop :=
  ∀ s, ∀ᵐ w ∂rootedClauseWarningLaw, bill (f s) w ≤ (g (view s w)).val

theorem askV_front (t : Cyl) : ∀ᵐ w ∂rootedClauseWarningLaw, ∀ s : Bool,
    bill (askV t s) w = ∫ r, integralVar t (s,(literalEdgeBits w).2,w.1.1,r) ∂vHalf w := by
  filter_upwards [fibre_split] with w hw
  let _ := hw.1
  let _ := hw.2.1
  intro s
  rw [hw.2.2]
  let f : MarkedPath → ℝ := fun r => integralVar t (s,(literalEdgeBits w).2,w.1.1,r)
  have ha : ∀ᵐ r ∂cHalf w,(rootWarning r.1 && rootWarning r.2) = (literalEdgeBits w).2 :=
    ProbabilityTheory.ae_cond_mem (clauseBitEvent_measurable _)
  calc
    _ = ∫ u, f u.1 ∂(vHalf w).prod (cHalf w) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with u hu
      change integralVar t (s,(rootWarning u.2.1 && rootWarning u.2.2),w.1.1,u.1) = _
      rw [hu]
    _ = _ := by rw [integral_fun_fst]; simp [f]

theorem askC_front (t : Cyl) : ∀ᵐ w ∂rootedClauseWarningLaw, ∀ s : Bool,
    bill (askC t s) w = ∫ r, askC t s (w.1,w.2.1,r) ∂cHalf w := by
  filter_upwards [fibre_split] with w hw
  let _ := hw.1
  let _ := hw.2.1
  intro s
  rw [hw.2.2]
  let f : MarkedPath × MarkedPath → ℝ := fun r => askC t s (w.1,w.2.1,r)
  have ha : ∀ᵐ r ∂vHalf w,rootWarning r = rootWarning w.2.1 :=
    ProbabilityTheory.ae_cond_mem (variableBitEvent_measurable _)
  calc
    _ = ∫ u, f u.2 ∂(vHalf w).prod (cHalf w) := by
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with u hu
      unfold f askC
      apply integral_congr_ae
      filter_upwards with z
      simp only [plant,hu]
    _ = _ := by rw [integral_fun_snd]; simp [f]

theorem to_local (t : Cyl) (g : UnitProbe) (h : Billed (askV t) g) : VRule t g := by
  have hu : ∀ᵐ w ∂rootedClauseWarningLaw, ∀ s : Bool,
      (∫ r, integralVar t (s,(literalEdgeBits w).2,w.1.1,r) ∂vHalf w) ≤ (g (view s w)).val := by
    filter_upwards [askV_front t,ae_all_iff.mpr h] with w hw hh
    intro s
    rw [← hw s]
    exact hh s
  have hu' : ∀ᵐ w ∂rootedClauseWarningLaw, ∀ s : Signs, ∀ i : Fin 3,
      localValue t (w,s) i ≤ (g (actualClauseNamedStream ((w,s),i.val))).val := by
    apply ae_all_iff.mpr
    intro s
    apply ae_all_iff.mpr
    intro i
    filter_upwards [(literalFront_rooted_preserving i).quasiMeasurePreserving.ae hu] with w hw
    rw [view_clause]
    have hr : decide (rootReceives w.2 i) = (literalEdgeBits (literalClauseFront i w)).2 := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      fin_cases i <;> simp [rootReceives,Fin.forall_fin_succ,rootWarning,tripleMarkAt,literalEdgeBits,
        literalClauseFront,literalFront]
    simp only [localValue,fixInput,hr]
    fin_cases i <;> exact hw _
  exact Measure.ae_ae_of_ae_compProd hu'

#print axioms to_local
#print axioms askC_front
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
