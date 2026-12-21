module

public import SATEnergyFixedWindowEvent
public import Mathlib.MeasureTheory.Integral.Pi
public import SATEnergyActualDepthZeroProductRead
@[expose] public section

/- Integrate -/
/-! Integrate the actual fresh slots (and only those) before the
conditional distribution of the marked tree is touched. -/
noncomputable section
open scoped Classical
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 270000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

def event (t : Cyl) (z : Var) : ℝ := if (accept t).1 z then 1 else 0
theorem event_b (t : Cyl) (z : Var) : event t z ∈ Set.Icc (0:ℝ) 1 := by
  unfold event;split <;> simp
theorem measurable_event (t : Cyl) : Measurable (event t) :=
  Measurable.ite (event_m t).1.setOf measurable_const measurable_const

theorem bounded {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f ν := by
  refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (h x).1];exact (h x).2

abbrev Input := Bool × Bool × WholeHalf × MarkedPath
def graft (u : Input) (z : Stack) : Var := (u.1,u.2.1,u.2.2.1,(fun n => (u.2.2.1,(u.2.2.2 n).2)),z)
def integralVar (t : Cyl) (u : Input) := ∫ z, event t (graft u z) ∂stack
theorem graft_m : Measurable (Function.uncurry graft) := by
  unfold Function.uncurry graft
  fun_prop
theorem intVar_m (t : Cyl) : Measurable (integralVar t) :=
  ((measurable_event t).comp graft_m).stronglyMeasurable.integral_prod_right'.measurable
theorem intVar_b (t : Cyl) (u : Input) : integralVar t u ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg fun z => (event_b _ _).1
  have h : Measurable (fun z => event t (graft u z)) :=
    ((measurable_event t).comp graft_m).comp (measurable_const.prodMk measurable_id)
  have hu := integral_mono (bounded (ν:=stack) h (fun z => event_b _ _))
    (integrable_const (1:ℝ)) (fun z => (event_b _ _).2)
  simpa [integralVar] using hu

def initialInput (w : SignedClauseWorld) (i : Fin 3) : Input :=
  (w.2 i,decide (rootReceives w.1.2 i),tripleBareAt w.1.1 i,tripleMarkAt w.1.2 i)
theorem input_m (i : Fin 3) : Measurable (fun w => initialInput w i) :=
  ((measurable_pi_apply i).comp measurable_snd).prodMk
    ((Layout.bit ((rootReceives_measurable i).comp (measurable_snd.comp measurable_fst))).prodMk
      (((tripleBareAt_measurable i).comp (measurable_fst.comp measurable_fst)).prodMk
        ((tripleMarkAt_measurable i).comp (measurable_snd.comp measurable_fst))))
theorem entry_data (w : Space) (i : Fin 3) :
    focus w (i,[]) = graft (initialInput w.1 i) (w.2 i) := by
  have hL : limb w (i,[]) = (tripleBareAt w.1.1.1 i,
      (fun n => (tripleBareAt w.1.1.1 i,(tripleMarkAt w.1.1.2 i n).2)),w.2 i) := by
    simp only [limb,walkHalves,List.length_nil,Nat.zero_add,subWord,List.nil_append]
  simp only [focus,flip,List.reverseRecOn_nil,Bool.not_not,hL,sceneIncoming,receivedWarning,
    graft,initialInput]

def score (p : Word) (T : Fin 3 → Cyl) (w : SignedClauseWorld) : ℝ :=
  if nativeMarked 0 w = p then ∏ i, integralVar (T i) (initialInput w i) else 0
def score₀ (p : Word) (T : Fin 3 → Cyl) (w : Space) : ℝ :=
  if nativeMarked 0 w.1 = p then
    ∏ i, event (T i) (graft (initialInput w.1 i) (w.2 i)) else 0

theorem score_meas (p : Word) (T : Fin 3 → Cyl) : Measurable (score₀ p T) :=
  Measurable.ite (((nativeMarked_meas 0).comp measurable_fst).eq measurable_const).setOf
    (Finset.measurable_prod _ fun i _ => ((measurable_event _).comp graft_m).comp
      (((input_m i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
    measurable_const
theorem score_b (p : Word) (T : Fin 3 → Cyl) (w : Space) :
    score₀ p T w ∈ Set.Icc (0:ℝ) 1 := by
  unfold score₀;split
  · exact ⟨Finset.prod_nonneg (fun _ _ => (event_b _ _).1),
      Finset.prod_le_one₀ (fun _ _ => (event_b _ _).1) (fun _ _ => (event_b _ _).2)⟩
  simp

theorem score_integral (p : Word) (T : Fin 3 → Cyl) :
    μ.real (passes p T) ≤ ∫ w, score p T w ∂actualClauseSignedWordBase := by
  let _ := base_prob
  have hi := bounded (ν:=μ) (score_meas p T) (score_b p T)
  have ht : ∫ w, score₀ p T w ∂μ = ∫ w, score p T w ∂actualClauseSignedWordBase := by
    rw [μ,integral_prod _ hi]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    unfold score₀ score
    by_cases hp : nativeMarked 0 w=p
    · simp only [hp,ite_true]
      exact integral_fintype_prod_eq_prod (fun i z => event (T i) (graft (initialInput w i) z))
    simp [hp]
  rw [←ht,← integral_indicator_one (passes_m p T)]
  apply integral_mono_ae ((integrable_const _).indicator (passes_m p T)) hi
  filter_upwards [rooted.quasiMeasurePreserving.ae actualRootedClause_matches] with w hw
  by_cases hp : w ∈ passes p T
  · rw [Set.indicator_of_mem hp,score₀,ite_eq_left hp.1]
    have hs := starts w hw T hp.2
    have hb (i) : event (T i) (graft (initialInput w.1 i) (w.2 i))=1 := by
      rw [←entry_data w i,event,ite_eq_left (hs i)]
    simp [hb]; exact le_rfl
  rw [Set.indicator_of_notMem hp]
  exact (score_b p T w).1

#print axioms score_integral
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

/- RootFactor -/
/-! The rooted product needs only one conditional law per *variable*
branch. Average the fresh ranks first, then condition on exactly the
three own warning bits. This does not assume independence under the
legal clause law. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 400000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev Signs := Fin 3 → Bool
abbrev Triple := Bool × Bool × Bool
def fixInput (t : Cyl) (w : SignedClauseWorld) (i : Fin 3) (r : MarkedPath) :=
  integralVar t (w.2 i,decide (rootReceives w.1.2 i),tripleBareAt w.1.1 i,r)
def localValue (t : Cyl) (w : SignedClauseWorld) (i : Fin 3) :=
  ∫ r, fixInput t w i r ∂ProbabilityTheory.cond (halfFullKernel (tripleBareAt w.1.1 i))
    (variableBitEvent (rootWarning (tripleMarkAt w.1.2 i)))

theorem value_nn (t : Cyl) (w : SignedClauseWorld) (i : Fin 3) :
    0 ≤ localValue t w i := integral_nonneg fun _ => (intVar_b _ _).1
theorem bits_m : Measurable clauseLocalWarnings :=
  (rootWarning_measurable.comp measurable_fst).prodMk
    ((rootWarning_measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (rootWarning_measurable.comp (measurable_snd.comp measurable_snd)))

theorem same_receive {r u : MarkedTriple} (h : clauseLocalWarnings u=clauseLocalWarnings r)
    (i : Fin 3) : rootReceives u i = rootReceives r i := by
  have he (j : Fin 3) : warningRead (tripleMarkAt u j) [] = warningRead (tripleMarkAt r j) [] := by
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2) h
  unfold rootReceives
  simp_rw [he]

theorem same_marked {r u : MarkedTriple} (h : clauseLocalWarnings u=clauseLocalWarnings r)
    (p : BareTriple) (s : Signs) :
    nativeMarked 0 ((p,u),s) = nativeMarked 0 ((p,r),s) := by
  rw [nativeMarked,nativeMarked,AtWordPort.mk.injEq]
  exact ⟨(actualClauseDepthZero_eq_iff_localWarnings p s u r).mpr h,HEq.rfl⟩

theorem freeze (z : Word) (T : Fin 3 → Cyl) (p : BareTriple) (s : Signs)
    (r u : MarkedTriple) (h : clauseLocalWarnings u=clauseLocalWarnings r) :
    score z T ((p,u),s) = if nativeMarked 0 ((p,r),s)=z then
      fixInput (T 0) ((p,r),s) 0 u.1 * (fixInput (T 1) ((p,r),s) 1 u.2.1 *
        fixInput (T 2) ((p,r),s) 2 u.2.2) else 0 := by
  unfold score
  rw [same_marked h]
  split
  · have he (i : Fin 3) :
        integralVar (T i) (initialInput ((p,u),s) i) =
        fixInput (T i) ((p,r),s) i (tripleMarkAt u i) := by
      simp only [initialInput,fixInput,same_receive h]
    simp_rw [he]
    rw [Fin.prod_univ_three,mul_assoc]
    rfl
  rfl

theorem factor (z : Word) (T : Fin 3 → Cyl) :
    ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p, ∀ s : Signs,
    finiteReadMean (clauseLegalMeasure p) clauseLocalWarnings
      (fun u => score z T ((p,u),s)) (clauseLocalWarnings r) =
      if nativeMarked 0 ((p,r),s)=z then ∏ i, localValue (T i) ((p,r),s) i else 0 := by
  filter_upwards [actualClauseDepthZeroWord_conditioned_product] with p hp
  filter_upwards [hp] with r hr
  intro s
  let q := clauseLegalMeasure p
  let K := ProbabilityTheory.cond q (clauseLocalWarnings ⁻¹' {clauseLocalWarnings r})
  let f := fun i => fixInput (T i) ((p,r),s) i
  let g := fun u : MarkedTriple => f 0 u.1*(f 1 u.2.1*f 2 u.2.2)
  let a := fun u => actualClauseSignedWord 0 ((p,u),s)
  have hA : a ⁻¹' {a r} = clauseLocalWarnings ⁻¹' {clauseLocalWarnings r} :=
    Set.ext fun u => actualClauseDepthZero_eq_iff_localWarnings p s u r
  have ha : ∀ᵐ u ∂K, clauseLocalWarnings u=clauseLocalWarnings r :=
    ProbabilityTheory.ae_cond_mem ((measurableSet_singleton _).preimage bits_m)
  rw [finiteReadMean_eq_integral_cond]
  by_cases hz : nativeMarked 0 ((p,r),s)=z
  · rw [ite_eq_left hz]
    calc
      _ = ∫ u, g u ∂K := integral_congr_ae
        (ha.mono fun u hu => (freeze z T p s r u hu).trans (ite_eq_left hz))
      _ = finiteReadMean q a g (a r) := by rw [finiteReadMean_eq_integral_cond,hA]
      _ = _ := by
        rw [Fin.prod_univ_three,mul_assoc]
        exact hr s (f 0) (f 1) (f 2)
  rw [ite_eq_right hz]
  exact (integral_congr_ae (ha.mono fun u hu =>
    (freeze z T p s r u hu).trans (ite_eq_right hz))).trans (integral_zero _ _)

#print axioms factor
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
