module

public import SATEnergyActualOpenLimit
public import Mathlib.MeasureTheory.Function.FactorsThrough
@[expose] public section

/-! A true signed edge stream, not a bare depth or the disconnected
product of finite-depth records, suffices as the state of every
bounded word query. Conditional expectation gives the transition on
that state. The convergence at a parent uses all child tests jointly. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
set_option Elab.async false
set_option maxHeartbeats 220000
namespace Response.SATModel.EnergyBridge
namespace StreamTest

abbrev Level := SignedLiteralEdgeReport
abbrev Cyl := WordCylinder (Level 0)
abbrev Stream := SignedLiteralStream
abbrev Tape := (d : ℕ) → Level d
abbrev openMap := fun n => projectSignedReport (Nat.zero_le n)
def read (T : Cyl) (b : Bool) (n : ℕ) : UnitProbe :=
  atDepth n (T.pull (openMap n)) b

section
variable {Ω : Type} [M : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : Ω → Stream)
abbrev Visible := (inferInstance : MeasurableSpace Tape).comap (fun w => (a w).val)
def Projects (f : Ω → ℝ) (g : UnitProbe) : Prop :=
  Measurable g ∧ (fun w => (g (a w)).val) =ᵐ[μ] μ[f | Visible a]
def Agrees (f : ℕ → UnitProbe) (g : UnitProbe) : Prop :=
  Tendsto (fun n => ∫⁻ w, ENNReal.ofReal |(f n (a w)).val - (g (a w)).val| ∂μ)
    atTop (𝓝 0)

theorem realization (ha : Measurable a) (f : Ω → ℝ) (hf : Measurable f)
    (hu : ∀ w, f w ∈ Set.Icc 0 1) :
    ∃ g : UnitProbe, Projects μ a f g := by
  have hm : Visible a ≤ M :=
    Measurable.comap_le (measurable_subtypeVal.comp ha)
  have hi : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu w).1]
      exact (hu w).2
  have hlo : 0 ≤ᵐ[μ] μ[f | Visible a] :=
    condExp_nonneg (Eventually.of_forall fun w => (hu w).1)
  have hhi : μ[f | Visible a] ≤ᵐ[μ] fun _ => (1:ℝ) := by
    have h := condExp_mono (m:=Visible a) hi (integrable_const (1:ℝ))
      (Eventually.of_forall fun w => (hu w).2)
    rw [condExp_const hm] at h
    exact h
  have hme : StronglyMeasurable[(inferInstance : MeasurableSpace Tape).comap
    (fun w => (a w).val)] (μ[f | Visible a]) := stronglyMeasurable_condExp
  obtain ⟨b,hb,he⟩ := hme.exists_eq_measurable_comp
  let g : UnitProbe := fun x => ⟨max 0 (min 1 (b x.val)),le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  have hg : Measurable (fun x : Stream => max 0 (min 1 (b x.val))) :=
    measurable_const.max (measurable_const.min (hb.measurable.comp measurable_subtypeVal))
  refine ⟨g,hg.subtype_mk,?_⟩
  filter_upwards [hlo,hhi] with w hw h
  change (0:ℝ) ≤ μ[f | Visible a] w at hw
  change μ[f | Visible a] w ≤ 1 at h
  change max 0 (min 1 (b (a w).val)) = _
  rw [← show μ[f | Visible a] w = b (a w).val from congrFun he w,
    min_eq_right h,max_eq_right hw]

omit [IsFiniteMeasure μ] in
theorem agrees_of_elp (ha : Measurable a) (f : Ω → ℝ) (F : ℕ → UnitProbe)
    (hF : ∀ n, Measurable (F n)) (g : UnitProbe) (hg : Projects μ a f g)
    (hLim : Tendsto (fun n => eLpNorm ((fun w => (F n (a w)).val) - μ[f | Visible a]) 1 μ)
      atTop (𝓝 0)) : Agrees μ a F g := by
  refine hLim.congr' (Eventually.of_forall fun n => ?_)
  have he := eLpNorm_congr_ae (μ:=μ) (p:=1)
    ((Filter.EventuallyEq.rfl (f:=fun w => (F n (a w)).val)).sub hg.2.symm)
  rw [he,eLpNorm_one_eq_lintegral_eNorm]
  · simp only [Pi.sub_apply,Real.eNorm_eq_ofReal_abs]
  · exact ((measurable_subtypeVal.comp ((hF n).comp ha)).sub
      (measurable_subtypeVal.comp (hg.1.comp ha))).aestronglyMeasurable

end

abbrev varAgrees := Agrees actualVariableNamedWorldLaw actualVariableNamedStream
abbrev clsAgrees := Agrees actualClauseNamedWorldLaw actualClauseNamedStream

def varGate (k : ℕ) (P : RootGate) (G : Fin k → UnitProbe) :=
  retain (variableGate k P) (trueVariableVector (extendProbe G))
def clsGate (k : ℕ) (P : RootGate) (G : Fin k → UnitProbe) :=
  retain (clauseGate k P) (trueClauseProduct (fun j => extendProbe G j.val))

inductive Law : Cyl → Bool → UnitProbe → Prop
  | any (b : Bool) : Law .any b (fun _ => ⟨1,zero_le_one,le_rfl⟩)
  | variableNode (k : ℕ) (P : RootGate) (T : Fin k → Cyl) (G : Fin k → UnitProbe)
      (g : UnitProbe) (child : ∀ j, Law (T j) true (G j))
      (rule : Projects actualVariableNamedWorldLaw actualVariableNamedStream (varGate k P G) g) :
      Law (.openWord k P T) false g
  | clauseNode (k : ℕ) (P : RootGate) (T : Fin k → Cyl) (G : Fin k → UnitProbe)
      (g : UnitProbe) (child : ∀ j, Law (T j) false (G j))
      (rule : Projects actualClauseNamedWorldLaw actualClauseNamedStream (clsGate k P G) g) :
      Law (.openWord k P T) true g

theorem Law.measurable {T b g} (h : Law T b g) : Measurable g := by
  cases h with
  | any => exact measurable_const
  | variableNode _ _ _ _ _ _ rule => exact rule.1
  | clauseNode _ _ _ _ _ _ rule => exact rule.1

theorem exists_law (T : Cyl) (b : Bool) : ∃ g, Law T b g := by
  induction T generalizing b with
  | any => exact ⟨_,.any b⟩
  | openWord k P T ih =>
    choose G hG using fun j => ih j (!b)
    have h (j : Fin k) := (hG j).measurable
    cases b
    · have hm : Measurable (variableGate k P) :=
        (measurable_of_countable _).comp (actualVariableNamedRead_measurable 0)
      have hv := trueVariableVector_measurable (fun j => extendProbe_measurable h j)
      obtain ⟨g,hg⟩ := realization actualVariableNamedWorldLaw _ actualVariableNamedStream_measurable
        (varGate k P G) (Measurable.ite (hm.eq measurable_const).setOf hv measurable_const)
        (fun w => by
          unfold varGate retain
          split
          · exact trueVariableVector_unit _ w
          · exact ⟨le_rfl,zero_le_one⟩)
      exact ⟨g,.variableNode k P T G g hG hg⟩
    · have hm : Measurable (clauseGate k P) :=
        (measurable_of_countable _).comp (actualClauseNamedRead_measurable 0)
      have hc := trueClauseProduct_measurable (fun j => extendProbe_measurable h j.val)
      obtain ⟨g,hg⟩ := realization actualClauseNamedWorldLaw _ actualClauseNamedStream_measurable
        (clsGate k P G) (Measurable.ite (hm.eq measurable_const).setOf hc measurable_const)
        (fun w => by
          unfold clsGate retain
          split
          · exact trueClauseProduct_unit _ w
          · exact ⟨le_rfl,zero_le_one⟩)
      exact ⟨g,.clauseNode k P T G g hG hg⟩

def Converges (T : Cyl) (b : Bool) (g : UnitProbe) : Prop :=
  match b with
  | false => varAgrees (read T false) g
  | true => clsAgrees (read T true) g

theorem Law.converges {T b g} (h : Law T b g) : Converges T b g := by
  induction h with
  | any b =>
    cases b <;> simp [Converges,varAgrees,clsAgrees,Agrees,read,atDepth,
      WordCylinder.pull,wordCylinderRead]
  | variableNode k P T G g child rule ih =>
    apply agrees_of_elp actualVariableNamedWorldLaw _ actualVariableNamedStream_measurable
      (varGate k P G) _ (fun n => atDepth_measurable _ _ _) g rule
    exact actualVariableOpen_limit k P (fun n j => (T j).pull (openMap n)) G
      (fun j => (child j).measurable) ih
  | clauseNode k P T G g child rule ih =>
    apply agrees_of_elp actualClauseNamedWorldLaw _ actualClauseNamedStream_measurable
      (clsGate k P G) _ (fun n => atDepth_measurable _ _ _) g rule
    exact actualClauseOpen_limit k P (fun n j => (T j).pull (openMap n)) G
      (fun j => (child j).measurable) ih

#print axioms exists_law
#print axioms Law.converges
end StreamTest
end Response.SATModel.EnergyBridge
end
