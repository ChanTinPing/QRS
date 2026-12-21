module

public import SATEnergyFixedWindowCanopyFit
@[expose] public section

/- Tape -/
/- Receiver -/
/-! Computing each hard mark from its actual incident hits. No
assumption on any distant variable, no condition on the truth value
of an unforced variable, and no clipping of either sign arm. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 240000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule

def hit (y : X 0) := visibleHit 0 y.2 = true
def pairAt (x : RootClauseScene) (v : Vtx) (s : Bool) (j : ℕ) : Prop :=
  warningRead (tripleMarkAt x.2 v.1) (v.2 ++ [(s,j,false)]) = true ∧
  warningRead (tripleMarkAt x.2 v.1) (v.2 ++ [(s,j,true)]) = true

def hasPair (x : RootClauseScene) (v : Vtx) (s : Bool) : Prop :=
  ∃ j, j < rootChildCount x.1 v s ∧ pairAt x v s j

theorem up_eq_pair (x : RootClauseScene) (hx : sceneMatches x) (v : Vtx) (s : Bool) :
    upwardHitFrom (tripleMarkAt x.2 v.1) v.2 s ↔ hasPair x v s := by
  have hb : (tripleMarkAt x.2 v.1 0).1 = tripleBareAt x.1 v.1 := (hx.2 v.1).1
  unfold upwardHitFrom completeLocalSafe
  rw [hb]
  push Not
  rfl

theorem valid_pairs (x : RootClauseScene) (hx : sceneMatches x) (v : Vtx)
    (hv : rootVariableExists x.1 v) :
    (warningRead (tripleMarkAt x.2 v.1) v.2 = true ↔ hasPair x v true) ∧
    ¬(hasPair x v true ∧ (sceneIncoming x v ∨ hasPair x v false)) := by
  have hb : (tripleMarkAt x.2 v.1 0).1 = tripleBareAt x.1 v.1 := (hx.2 v.1).1
  have hl := (hx.2 v.1).2 v.2 (by
    change v.2 ∈ boundedAddresses _ (tripleMarkAt x.2 v.1 0).1
    rw [hb]
    exact ((mem_next_boundedAddresses _ _ _).mp hv).1)
  have hc := actualSceneIncoming_compatible x hx v hv
  rw [← up_eq_pair x hx v true,← up_eq_pair x hx v false]
  unfold completeLocalLegal at hl
  unfold upwardHitFrom
  tauto

theorem entry_or_child (p : Word) (s : Bool) :
    signedWordSeesHit (visibleHit 0) p.1 s ↔
      ((arrival p).1=s ∧ hit (arrival p)) ∨
      (∃ k y, free p false k y ∧ y.1=s ∧ hit y) := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i=p.2
    · subst i; exact Or.inl hi
    exact Or.inr ⟨_,_,⟨i,Or.inr h,rfl,rfl⟩,hi⟩
  rintro (h|⟨k,y,⟨i,_,rfl,rfl⟩,hi⟩)
  · exact ⟨p.2,h⟩
  exact ⟨i,hi⟩

/-- A readout guard at an oriented variable. -/
structure Incident (g : Coding) (x : RootClauseScene) (f : Dict) : Prop where
  var_sign : ∀ v, rootVariableExists x.1 v →
    (arrival (f (g.vv v))).1 = frameGauge (g.frame v) true
  var_hit : ∀ v, rootVariableExists x.1 v → (hit (arrival (f (g.vv v))) ↔ sceneIncoming x v)
  cl_sign : ∀ v s j, rootClauseExists x.1 (some (v,s,j)) →
    (arrival (f (g.cc (some (v,s,j))))).1 = frameGauge (g.frame v) (!s)
  cl_hit : ∀ v s j, rootClauseExists x.1 (some (v,s,j)) →
    (hit (arrival (f (g.cc (some (v,s,j))))) ↔ pairAt x v s j)
  arms : ∀ v, rootVariableExists x.1 v → ∀ k y,
    free (f (g.vv v)) false k y ↔
      ∃ s j, j < rootChildCount x.1 v s ∧ k=g.sockets v (s,j) ∧
        y=arrival (f (g.cc (some (v,s,j))))

namespace Incident
variable {g : Coding} {x : RootClauseScene} {f : Dict} (h : Incident g x f)
include h

theorem hits (v : Vtx) (hv : rootVariableExists x.1 v) (s : Bool) :
    signedWordSeesHit (visibleHit 0) (f (g.vv v)).1 s ↔
      (frameGauge (g.frame v) true=s ∧ sceneIncoming x v) ∨
      (∃ b, frameGauge (g.frame v) (!b)=s ∧ hasPair x v b) := by
  rw [entry_or_child (f (g.vv v)),h.var_sign v hv,h.var_hit v hv]
  apply or_congr_right
  constructor
  · rintro ⟨k,y,hk,hs,hy⟩
    obtain ⟨b,j,hj,rfl,rfl⟩ := (h.arms v hv _ _).1 hk
    exact ⟨b,(h.cl_sign v b j ⟨hv,hj⟩).symm.trans hs,j,hj,(h.cl_hit v b j ⟨hv,hj⟩).1 hy⟩
  rintro ⟨b,hb,j,hj,hpair⟩
  exact ⟨_,_,(h.arms v hv _ _).2 ⟨b,j,hj,rfl,rfl⟩,(h.cl_sign v b j ⟨hv,hj⟩).trans hb,
    (h.cl_hit v b j ⟨hv,hj⟩).2 hpair⟩

theorem read_hard (hx : sceneMatches x) (v : Vtx) (hv : rootVariableExists x.1 v) :
    hardMarkFromWordHits (visibleHit 0) (f (g.vv v)).1 =
      (sceneHardMark x v).map (frameGauge (g.frame v)) := by
  obtain ⟨hw,hc⟩ := valid_pairs x hx v hv
  have hu := up_eq_pair x hx v false
  have ht := h.hits v hv true
  have hf := h.hits v hv false
  unfold hardMarkFromWordHits sceneHardMark
  cases hq : g.frame v <;> simp only [hq,frameGauge,Bool.exists_bool,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,false_and,true_and,or_false,
    false_or] at ht hf
  all_goals
    split_ifs <;> first | rfl | exfalso; tauto

#print axioms read_hard
end Incident
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Follow -/
/-! A scene and the choices made before inspecting any clock give
one measurable transcript, even with unbounded degrees. A transcript
can be tested without executing any computation on a random queue:
it is the intersection of finitely many coordinate equalities. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory
set_option Elab.async false
set_option maxHeartbeats 210000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank
open RepairClockInput Schedule
attribute [local instance] listSpace listSingle

def Runs (r : ℕ) (f : Dict) (a : List Job) (l : PlainWindow 0) : Prop :=
  terminal r (some (a.map Prod.snd)) l ∧
    ∀ z ∈ labelled frontier a l, z.2=f z.1.1

def Follows (r : ℕ) (f : Dict) : PlainWindow 0 → Prop
  | [] => False
  | p::l => p=f [] ∧ Runs r f (opening r p) l

theorem run_step (r : ℕ) (f : Dict) (z : Job) (a : List Job) (p : Word) (l : PlainWindow 0) :
    Runs r f (z::a) (p::l) ↔ p=f z.1 ∧ Runs r f (a ++ frontier z p) l := by
  simp only [Runs,terminal,List.map_cons,ne_eq,Option.some.injEq,List.cons_ne_nil,not_false_eq_true,
    true_and,push_children,labelled,List.forall_mem_cons]
  tauto

theorem run_uniq (r : ℕ) (f : Dict) (a : List Job) (l m : PlainWindow 0)
    (hl : Runs r f a l) (hm : Runs r f a m) : l=m := by
  induction l generalizing m a with
  | nil =>
    have he := hl.1
    simp [terminal] at he
    subst a
    cases m
    · rfl
    exact (hm.1.1 rfl).elim
  | cons p l ih =>
    rcases a with _|⟨u,a⟩
    · exact (hl.1.1 rfl).elim
    rcases m with _|⟨q,m⟩
    · have he := hm.1; simp [terminal] at he
    obtain ⟨rfl,hl⟩ := (run_step _ _ _ _ _ _).mp hl
    obtain ⟨rfl,hm⟩ := (run_step _ _ _ _ _ _).mp hm
    exact congrArg (_ :: ·) (ih _ _ hl hm)

theorem follows_uniq (r : ℕ) (f : Dict) (l m : PlainWindow 0)
    (hl : Follows r f l) (hm : Follows r f m) : l=m := by
  rcases l with _|⟨p,l⟩
  · exact hl.elim
  rcases m with _|⟨q,m⟩
  · exact hm.elim
  obtain ⟨rfl,hl⟩ := hl
  obtain ⟨rfl,hm⟩ := hm
  exact congrArg (_ :: ·) (run_uniq _ _ _ _ _ hl hm)

theorem follows_exists (r : ℕ) (f : Dict) : ∃ l, Follows r f l := by
  let P : Queue (X 0) → Prop
    | none => ∃ l, Follows r f l
    | some t => ∀ a : List Job, a.map Prod.snd=t → ∃ l, Runs r f a l
  apply all_windows r P
  · intro a ha
    simp only [List.map_eq_nil_iff] at ha
    subst a
    exact ⟨[],rfl,by simp [labelled]⟩
  rintro (_|t) ht ih
  · have hi := ih (f [])
    rw [initial] at hi
    obtain ⟨l,hl⟩ := hi _ rfl
    exact ⟨f []::l,rfl,hl⟩
  rintro (_|⟨z,a⟩) ha
  · exact (ht (congrArg some ha.symm)).elim
  subst t
  have hi := ih (f z.1)
  rw [List.map_cons,push_children] at hi
  obtain ⟨l,hl⟩ := hi _ rfl
  exact ⟨f z.1::l,(run_step _ _ _ _ _ _).2 ⟨rfl,hl⟩⟩

def tape (r : ℕ) (f : Dict) := Classical.choose (follows_exists r f)
theorem tape_iff (r : ℕ) (f : Dict) (l : PlainWindow 0) : tape r f=l ↔ Follows r f l :=
  ⟨fun he => he ▸ Classical.choose_spec (follows_exists r f),
    follows_uniq r f _ _ (Classical.choose_spec (follows_exists r f))⟩

theorem tape_measurable (r : ℕ) : Measurable (tape r) := by
  apply measurable_to_countable'
  intro l
  have h : tape r ⁻¹' {l} = {f | Follows r f l} := Set.ext fun f => tape_iff _ _ _
  rw [h]
  rcases l with _|⟨p,l⟩
  · exact MeasurableSet.empty
  apply Measurable.setOf
  refine (measurable_const.eq (measurable_pi_apply [])).and ((measurable_const).and ?_)
  refine Measurable.forall fun z => ?_
  by_cases h : z ∈ labelled frontier (opening r p) l
  · simp only [h,forall_true_left]; exact measurable_const.eq (measurable_pi_apply z.1.1)
  · simp only [h,false_implies]; exact measurable_const

theorem tape_fit (x : RootClauseScene) (g : Coding) (f : Dict) (h : Splice g x f)
    (caps : List ℕ) : PhysicalFit caps x (tape (2*caps.sum+2) f) := by
  generalize he : tape (2*caps.sum+2) f = l
  have hf := (tape_iff _ _ _).1 he
  rcases l with _|⟨p,l⟩
  · exact hf.elim
  obtain ⟨rfl,hl,ha⟩ := hf
  exact actual_fit (h.onward _) l (by rw [terminal,initial];exact ⟨by simp,hl⟩) ha

#print axioms tape_measurable
#print axioms tape_fit
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank
end

/- Pullback -/
/-! The dictionary can live on *any* extension of the real scene.
A coupling need not be disintegrated and no measurable choice of
orientations or slot permutations is needed beyond the reads. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 220000
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge.StreamTest
open WindowTrace FixedBank Schedule
attribute [local instance] listSpace listSingle
attribute [local instance 2500] FixedBank.bankFin

structure Atlas (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  scene : Ω → RootClauseScene
  table : Ω → Dict
  law : MeasurePreserving scene μ rootedClauseWarningLaw
  reads : Measurable table
  valid : ∀ᵐ w ∂μ, ∃ g, Splice g (scene w) (table w)
  arity : ∀ᵐ w ∂μ, (table w []).1.1 = 3

namespace Atlas
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Atlas Ω μ)
def joint (r : ℕ) (w : Ω) := (A.scene w,tape r (A.table w))

omit [IsProbabilityMeasure μ] in
theorem visible (r : ℕ) : Measurable (A.joint r) :=
  A.law.measurable.prodMk ((tape_measurable r).comp A.reads)

def Fibre (r : ℕ) (l : PlainWindow 0) := {w | Follows r (A.table w) l}

omit [IsProbabilityMeasure μ] in
theorem fibre (r : ℕ) (l : PlainWindow 0) :
    ((μ.map (A.joint r)).map Prod.snd).real {l} = μ.real (A.Fibre r l) := by
  rw [Measure.real,Measure.real,Measure.map_apply measurable_snd (measurableSet_singleton _),
    Measure.map_apply (A.visible r) (measurable_snd (measurableSet_singleton _))]
  exact congrArg (fun s => (μ s).toReal) (Set.ext fun w => tape_iff r (A.table w) l)

def Dominated : Prop :=
  ∀ (r : ℕ) (p : Word) (t : PlainWindow 0), p.1.1=3 → terminal r none (p::t) →
    0 < μ.real (A.Fibre r (p::t)) →
      ∃ T : Fin 3 → Cyl, Compiled r p t T ∧ ∀ G : Fin 3 → UnitProbe,
        (∀ i, Law (T i) false (G i)) →
          μ.real (A.Fibre r (p::t)) ≤ ∫ w, payment (gate p) G w ∂actualClauseSignedWordBase

theorem actual (h : A.Dominated) : ActualWindows := by
  intro caps
  let r := 2*caps.sum+2
  let ν := μ.map (A.joint r)
  have hj := A.visible r
  have hν := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).2
    (inferInstance : IsProbabilityMeasure μ)
  let T := fun w => tape r (A.table w)
  have hT : Measurable T := (tape_measurable r).comp A.reads
  let _ : IsProbabilityMeasure ν := hν
  let _ : IsProbabilityMeasure (ν.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hν
  refine ⟨ν.map Prod.snd,inferInstance,limit_of_witness r _ ?_,?_⟩
  case refine_2 =>
    intro δ _ L
    let U (i : Bank caps L) := observe r (FixedBank.test δ caps L (visibleHit 0) i)
    have hm (i) : MeasurableSet (U i) := trivial
    have he (i) : (ν.map Prod.snd).real (U i) = μ.real (T ⁻¹' U i) := by
      rw [Measure.real,Measure.real,Measure.map_apply measurable_snd (hm i),
        Measure.map_apply hj (measurable_snd (hm i))]
      rfl
    change Probe.avg _ (fun i => (ν.map Prod.snd).real (U i)) ≤ _
    simp_rw [he]
    apply compare_banks μ rootedClauseWarningLaw (actualClockLabelLaw δ) _ A.law _
      (fun i => T ⁻¹' U i) (fun i => hT (hm i)) (cappedRootFailure caps)
    filter_upwards [A.valid] with w hw
    obtain ⟨g,hg⟩ := hw
    have hf : PhysicalFit caps (A.scene w) (T w) := tape_fit _ g _ hg _
    change Probe.avg _ (fun i => if T w ∈ U i then (1:ℝ) else 0) ≤ _
    cases ht : T w with
    | nil => rw [ht] at hf;exact hf.elim
    | cons p l => rw [ht] at hf; exact fits_test δ caps _ L p _ hf
  intro l hpos
  rw [show ν = μ.map (A.joint r) from rfl,A.fibre] at hpos
  have he : ∃ w, w∈A.Fibre r l ∧ (A.table w []).1.1=3 := by
    by_contra! hn
    have hz : μ (A.Fibre r l) = 0 := by
      apply measure_mono_null (show A.Fibre r l ⊆ {w | ¬ (A.table w []).1.1=3} from fun w hw => hn w hw)
      exact A.arity
    simp [Measure.real,hz] at hpos
  obtain ⟨w,hw,hk⟩ := he
  rcases l with _|⟨p,t⟩
  · exact hw.elim
  obtain ⟨rfl,hl,_⟩ := hw
  have ht : terminal r none (A.table w []::t) := by rw [terminal,initial];exact ⟨by simp,hl⟩
  obtain ⟨T,hT,hG⟩ := h r _ _ hk ht hpos
  exact ⟨_,_,rfl,hk,ht,T,hT,fun G h' => (A.fibre r _).le.trans (hG G h')⟩

theorem realization (h : A.Dominated) (p : Redraw.PriceOffer newDraw) :
    Boundary.Realization 0 :=
  new_realization (native_transport (comparison_of_windows (A.actual h))) p

#print axioms realization
end Atlas
end Response.SATModel.EnergyBridge.StreamTest
end
