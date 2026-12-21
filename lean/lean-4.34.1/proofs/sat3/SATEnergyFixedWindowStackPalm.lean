module

public import SATEnergyFixedWindowClauseBridge
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section

/- StackSplit -/

/-! Split an actual countable seed tree as its root lottery and an
independent pair of fresh subtrees for every signed child slot. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


abbrev Child := Bool × ℕ
abbrev Tail := Child × Fin 2 × TapeAddress
abbrev Banks : Fin 2 → Type := ![Unit,Tail]

def headBit (b : Fin 2) := decide (b.val=1)
def branch (k : Child) (b : Fin 2) (t : TapeAddress) : TapeAddress :=
  (k.1,k.2,headBit b)::t
def splitTape : TapeAddress ≃ Sigma Banks where
  toFun
   | [] => ⟨0,()⟩
   | (s,n,b)::t => ⟨1,(s,n),(if b then 1 else 0),t⟩
  invFun := fun x => Fin.cases (fun _ : Banks 0 => ([] : TapeAddress))
    (fun i => Fin.cases (fun p : Banks 1 => branch p.1 p.2.1 p.2.2)
      (fun j => Fin.elim0 j) i) x.1 x.2
  left_inv := by rintro (_|⟨⟨s,n,_|_⟩,t⟩) <;> rfl
  right_inv := by
    rintro ⟨i,x⟩
    fin_cases i
    · change Unit at x
      cases x; rfl
    · change Tail at x
      obtain ⟨⟨s,n⟩,b,t⟩ := x
      fin_cases b <;> rfl

theorem split_preserving :
    MeasurePreserving (fun z : Stack => (z [],fun p : Tail => z (branch p.1 p.2.1 p.2.2)))
      stack (lottery.prod (Measure.infinitePi fun _ : Tail => lottery)) := by
  let M := fun i : Fin 2 => Measure.infinitePi fun _ : Banks i => lottery
  have h : MeasurePreserving (fun z : Stack => fun p : Sigma Banks => z (splitTape.symm p))
      stack (Measure.infinitePi fun _ : Sigma Banks => lottery) := by
    refine ⟨by fun_prop,?_⟩
    have he : (fun z : Stack => fun p : Sigma Banks => z (splitTape.symm p)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => Lottery) splitTape) := by
      funext z p
      obtain ⟨a,rfl⟩ := splitTape.surjective p
      rw [Equiv.symm_apply_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    rw [he]
    exact Measure.infinitePi_map_piCongrLeft (fun _ => lottery) splitTape
  have h' : MeasurePreserving (MeasurableEquiv.piCurry (fun i j => Lottery :
        (i : Fin 2) → Banks i → Type))
      (Measure.infinitePi fun _ : Sigma Banks => lottery) (Measure.pi M) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.infinitePi_map_piCurry (fun i (_ : Banks i) => lottery),Measure.infinitePi_eq_pi]
  have ht := (measurePreserving_piFinTwo M).comp (h'.comp h)
  have hu : MeasurePreserving (fun z : Banks 0 → Lottery => z ()) (M 0) lottery :=
    measurePreserving_eval_infinitePi (fun _ : Banks 0 => lottery) ()
  let _ : SFinite (M 1) := by unfold M; infer_instance
  have hv : MeasurePreserving (id : (Banks 1 → Lottery) → _) (M 1) (M 1) := MeasurePreserving.id _
  exact (measurePreserving_pair hu hv).comp ht

#print axioms split_preserving
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- StackPair -/

/-! The two sibling subtrees are indexed by Boolean ground labels but
their probabilities use the ordered-pair product. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


def twins (z : Stack) (k : Child) : Two :=
  (fun t => z ((k.1,k.2,false)::t),fun t => z ((k.1,k.2,true)::t))
abbrev pairsLaw := Measure.infinitePi (fun _ : Child => stack.prod stack)
def splitSeeds (z : Stack) : Lottery × (Child → Two) := (z [],twins z)
theorem twins_preserved : MeasurePreserving
    (fun z : Tail → Lottery => fun k : Child =>
      ((fun t => z (k,0,t)),fun t => z (k,1,t)))
    (Measure.infinitePi (fun _ : Tail => lottery)) pairsLaw := by
  let A := Measure.infinitePi fun _ : Fin 2 × TapeAddress => lottery
  let f := fun z : Fin 2 × TapeAddress → Lottery =>
    ((fun t => z (0,t)),fun t => z (1,t))
  have h : MeasurePreserving f A (stack.prod stack) := by
    have h₁ : MeasurePreserving (MeasurableEquiv.curry (Fin 2) TapeAddress Lottery) A
        (Measure.pi fun _ : Fin 2 => stack) := by
      refine ⟨by fun_prop,?_⟩
      exact (Measure.infinitePi_map_curry (fun _ : Fin 2 => fun _ : TapeAddress => lottery)).trans
        (Measure.infinitePi_eq_pi (fun _ : Fin 2 => stack))
    exact (measurePreserving_finTwoArrow stack).comp h₁
  have h₂ : MeasurePreserving (MeasurableEquiv.curry Child (Fin 2 × TapeAddress) Lottery)
      (Measure.infinitePi (fun _ : Tail => lottery)) (Measure.infinitePi fun _ : Child => A) :=
    ⟨by fun_prop,Measure.infinitePi_map_curry (fun _ : Child => fun _ : Fin 2 × TapeAddress => lottery)⟩
  have h₃ : MeasurePreserving (fun z : Child → Fin 2 × TapeAddress → Lottery => fun k => f (z k))
     (Measure.infinitePi fun _ : Child => A) pairsLaw := by
    refine ⟨Measurable.of_eval fun k => h.measurable.comp (measurable_pi_apply k),?_⟩
    rw [Measure.infinitePi_map_pi (fun _ : Child => A) (f:=fun _ => f) (fun _ => h.measurable),h.map_eq]
  exact h₃.comp h₂

theorem split_law : MeasurePreserving splitSeeds stack (lottery.prod pairsLaw) :=
  (measurePreserving_pair (MeasurePreserving.id _) twins_preserved).comp split_preserving

#print axioms split_law
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- StackFork -/

/-! Simultaneous child seeds under any injective naming of the finite
physical slots. The insertion ticket is independent of every selected
clause position and of both sibling seed trees. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem restrict_pi {I J A : Type} [Fintype I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {e : I → J} (he : Function.Injective e) :
    MeasurePreserving (fun z : J → A => fun i => z (e i))
      (Measure.infinitePi fun _ => μ) (Measure.pi fun _ => μ) := by
  let t := Equiv.ofInjective e he
  have ht : MeasurePreserving (Set.range e).domRestrict
      (Measure.infinitePi fun _ : J => μ) (Measure.infinitePi fun _ : Set.range e => μ) :=
    ⟨by fun_prop,Measure.infinitePi_map_restrict' _⟩
  have hu : MeasurePreserving (fun z : Set.range e → A => fun i => z (t i))
      (Measure.infinitePi fun _ => μ) (Measure.pi fun _ => μ) := by
    refine ⟨by fun_prop,?_⟩
    have h : (fun z : Set.range e → A => fun i => z (t i)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => A) t.symm) := by
      funext z i
      obtain ⟨a,rfl⟩ := t.symm.surjective i
      rw [Equiv.apply_symm_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    rw [h]
    exact (Measure.infinitePi_map_piCongrLeft (fun _ => μ) t.symm).trans
      (Measure.infinitePi_eq_pi (fun _ : I => μ))
  exact hu.comp ht

def fork {I : Type} (n : ℕ) (e : I → Child) (z : Stack) :
    Fin (n+1) × (I → PairSeed) := ((z []).1 n,fun i => ((z []).2 (e i),twins z (e i)))
theorem fork_law {I : Type} [Fintype I] (n : ℕ) {e : I → Child} (he : Function.Injective e) :
    MeasurePreserving (fork n e) stack
      ((probeMeasure (Probe.uniform (Fin (n+1)))).prod (Measure.pi fun _ => pairSeed)) := by
  let L := probeMeasure (Probe.uniform (Fin (n+1)))
  have hp : MeasurePreserving (fun z : Places => z n) placeLaw L :=
    measurePreserving_eval_infinitePi _ _
  have h₁ := (measurePreserving_pair (measurePreserving_pair hp (restrict_pi sibLaw he))
    (restrict_pi (stack.prod stack) he)).comp split_law
  have h₂ := measurePreserving_prodAssoc L (Measure.pi fun _ : I => sibLaw)
    (Measure.pi fun _ : I => stack.prod stack)
  have h₃ := (measurePreserving_arrowProdEquivProdArrow Sibs Two I
    (fun _ => sibLaw) (fun _ => stack.prod stack)).symm
  exact (measurePreserving_pair (MeasurePreserving.id L) h₃).comp (h₂.comp h₁)

#print axioms fork_law
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- ForkAverage -/

/-! The finite Palm average is over the insertion rank on its actual
degree layer.  No exchangeability of child tests is required. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


def rankMean (n : ℕ) (f : Fin (n+1) → ℝ) :=
  ∫ j,f j ∂probeMeasure (Probe.uniform (Fin (n+1)))

theorem fork_average {I : Type} [Fintype I] (n : ℕ) {e : I → Child} (he : Function.Injective e)
    {a : Stack → ℝ} (ha : Integrable a stack) (gate : Fin (n+1) → Bool)
    (f : Fin (n+1) → I → PairSeed → ℝ)
    (hm : ∀ j i, Measurable (f j i)) (hb : ∀ j i x, f j i x ∈ Icc (0:ℝ) 1)
    (hle : ∀ z : Stack, a z ≤
      if gate (fork n e z).1 then ∏ i,f (fork n e z).1 i ((fork n e z).2 i) else 0) :
    (∫ z,a z ∂stack) ≤ rankMean n fun j => if gate j then
      ∏ i, (∫ x,f j i x ∂pairSeed) else 0 := by
  let L := probeMeasure (Probe.uniform (Fin (n+1)))
  let K := Measure.pi (fun _ : I => pairSeed)
  let B : Fin (n+1) × (I → PairSeed) → ℝ := fun w =>
    if gate w.1 then ∏ i,f w.1 i (w.2 i) else 0
  have mB : Measurable B := by
    apply measurable_from_prod_countable_right
    intro j
    unfold B
    by_cases h : gate j=true
    · simp only [ite_eq_left h]
      exact Finset.measurable_prod _ fun i _ => (hm j i).comp (measurable_pi_apply i)
    simp only [ite_eq_right h]
    exact measurable_const
  have hB (x) : B x ∈ Icc (0:ℝ) 1 := by
    unfold B;split
    · exact ⟨Finset.prod_nonneg (fun _ _ => (hb _ _ _).1),
        Finset.prod_le_one₀ (fun _ _ => (hb _ _ _).1) (fun _ _ => (hb _ _ _).2)⟩
    simp
  have h := fork_law n he
  have hi : Integrable B (L.prod K) := bounded mB hB
  refine (integral_mono ha (bounded (mB.comp h.measurable) (fun _ => hB _)) hle).trans_eq ?_
  change (∫ z,B (fork n e z) ∂stack) = _
  rw [←integral_map h.measurable.aemeasurable mB.aestronglyMeasurable,h.map_eq,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with j
  unfold B
  by_cases g : gate j=true
  · simp only [ite_eq_left g]
    exact integral_fintype_prod_eq_prod (f j)
  simp only [ite_eq_right g,integral_zero]
#print axioms fork_average
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end


/- Spawn -/

/-! One variable insertion at an arbitrary fixed rank. We keep the
two histories of an attached clause together. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

abbrev Letter := MarkedPath × MarkedPath
def addr {p : WholeHalf} (c : PhysicalClauseIndex p) : Child := (c.1,c.2.val)
theorem addr_inj (p : WholeHalf) : Function.Injective (@addr p) := by
  rintro ⟨s,j⟩ ⟨t,i⟩ h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  exact congrArg (Sigma.mk s) (Fin.ext h)

def row (p : WholeHalf) (c : PhysicalClauseIndex p) :=
  (actualChild p c.1 c.2 false,actualChild p c.1 c.2 true)
def pairAt (p : WholeHalf) (c : PhysicalClauseIndex p) (u : Letter) (b : Bool) (r : PairSeed) : Pair :=
  (b,false,r.1,
    (graft (false,false,(row p c).1,u.1) r.2.1).2.2,
    (graft (false,false,(row p c).2,u.2) r.2.2).2.2)

def childTest (t : Cyl) (s b : Bool) (p : WholeHalf) (c : PhysicalClauseIndex p)
    (u : Letter) (r : PairSeed) : ℝ :=
  testPair t (s,b,(pairAt p c u s r).2.2)
def childValue (t : Cyl) (s b : Bool) (p : WholeHalf) (c : PhysicalClauseIndex p) (u : Letter) : ℝ :=
  ∫ r, childTest t s b p c u r ∂pairSeed

theorem childTest_m (t : Cyl) (s b : Bool) (p : WholeHalf) (c : PhysicalClauseIndex p) :
    Measurable (Function.uncurry (childTest t s b p c)) := by
  unfold Function.uncurry childTest
  refine (testPair_m t).comp (show Measurable (fun z : Letter × PairSeed =>
    (s,b,(pairAt p c z.1 s z.2).2.2)) from ?_)
  unfold pairAt graft
  fun_prop
theorem childValue_m (t : Cyl) (s b : Bool) (p : WholeHalf) (c : PhysicalClauseIndex p) :
    Measurable (childValue t s b p c) :=
  (childTest_m t s b p c).stronglyMeasurable.integral_prod_right'.measurable

def seedAt {p : WholeHalf} (c : PhysicalClauseIndex p) (z : Stack) : PairSeed :=
  ((z []).2 (addr c),twins z (addr c))
def own (s : Bool) (q : Bool) (p : WholeHalf) (r : MarkedPath) (z : Stack) :=
  graft (s,q,p,r) z
def issue (q : Bool) (p : WholeHalf) (r : MarkedPath) (a : Bool) :=
  release (own false q p r (fun _ => (fun _ => 0,fun _ => (0,false,false)))) a
def shade (s a : Bool) := frameGauge (!s) (!a)
theorem spawn_test (t : Cyl) (s q : Bool) (p : WholeHalf) (r : MarkedPath) (z : Stack)
    (c : PhysicalClauseIndex p) :
    testPair t (spawn (own s q p r z) c.1 c.2.val) =
    childTest t (shade s c.1) (issue q p r c.1) p c (decodeActualClauseReports p r c) (seedAt c z) := by
  rfl

#print axioms spawn_test
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
