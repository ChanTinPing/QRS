module

public import SATEnergyFixedWindowPalmLayout
public import SATEnergyFixedWindowDemand
@[expose] public section

/- Seed -/
/-! Pre-clock positional randomness. Each variable carries a fresh
uniform insertion rank at every possible arm size. At every incident
child clause independently pick the arriving slot and the two fresh
signs. Only live positions are ever read. No size bias or independent
redraw of the *messages* is introduced. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER
set_option Elab.async false
set_option maxHeartbeats 280000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput
abbrev Places := (n : ℕ) → Fin (n+1)
abbrev Sibs := Fin 3 × Bool × Bool
abbrev Arms := Bool × ℕ → Sibs
abbrev Lottery := Places × Arms
abbrev Stack := TapeAddress → Lottery
abbrev Seed := Fin 3 → Stack
abbrev Space := SignedClauseWorld × Seed

def placeLaw : Measure Places :=
  Measure.infinitePi (fun n : ℕ => probeMeasure (Probe.uniform (Fin (n+1))))
instance : IsProbabilityMeasure placeLaw := by unfold placeLaw; infer_instance
def sibLaw : Measure Sibs :=
  (probeMeasure (Probe.uniform (Fin 3))).prod ((probeMeasure fairBitLaw).prod (probeMeasure fairBitLaw))
instance : IsProbabilityMeasure sibLaw := by unfold sibLaw; infer_instance
def lottery : Measure Lottery := placeLaw.prod (Measure.infinitePi (fun _ : Bool × ℕ => sibLaw))
instance : IsProbabilityMeasure lottery := by unfold lottery; infer_instance
def stack : Measure Stack := Measure.infinitePi (fun _ : TapeAddress => lottery)
instance : IsProbabilityMeasure stack := by unfold stack; infer_instance
def seed : Measure Seed := Measure.pi (fun _ : Fin 3 => stack)
instance : IsProbabilityMeasure seed := by unfold seed; infer_instance
def μ : Measure Space := actualClauseSignedWordBase.prod seed
instance : IsProbabilityMeasure μ := by let _ := base_prob; unfold μ; infer_instance

def flip (w : Space) (v : Vtx) : Bool :=
  v.2.reverseRecOn (motive:=fun _ : TapeAddress => Bool)
    (!(w.1.2 v.1)) (fun l c _ =>
      let y := (w.2 v.1 l).2 (c.1,c.2.1)
      if c.2.2 then !y.2.2 else !y.2.1)
def arrange (w : Space) : Cl → Equiv.Perm (Fin 3)
  | none => Equiv.refl _
  | some (v,s,j) => frontOrder (((w.2 v.1 v.2).2 (s,j)).1)

def layout (w : Space) : Layout w.1.1 where
  orient := flip w
  order v := Order.palm (N:=rootChildCount w.1.1.1 v) (flip w v)
    ((w.2 v.1 v.2).1 (rootChildCount w.1.1.1 v false))
  perm := arrange w

theorem rooted : MeasurePreserving (fun w : Space => w.1.1) μ rootedClauseWarningLaw :=
  measurePreserving_fst.comp measurePreserving_fst

theorem ticket (v : Vtx) : Measurable (fun w : Space => w.2 v.1 v.2) :=
  (measurable_pi_apply v.2).comp ((measurable_pi_apply v.1).comp measurable_snd)

theorem sign_m (v : Vtx) : Measurable (fun w => (layout w).orient v) := by
  change Measurable (fun w => flip w v)
  rcases v with ⟨i,u⟩
  induction u using List.reverseRecOn with
  | nil =>
    have h : Measurable (fun w : Space => w.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    simp only [flip,List.reverseRecOn_nil]
    exact (measurable_of_countable Bool.not).comp h
  | append_singleton u c _ =>
    simp only [flip,List.reverseRecOn_concat]
    exact (measurable_of_countable (fun z : Sibs => if c.2.2 then !z.2.2 else !z.2.1)).comp
      ((measurable_pi_apply (c.1,c.2.1)).comp (measurable_snd.comp (ticket (i,u))))

theorem perm_m (c : Cl) (i : Fin 3) : Measurable (fun w => (layout w).perm c i) := by
  rcases c with _|⟨v,s,j⟩
  · exact measurable_const (a:=i)
  exact (measurable_of_countable (fun z : Sibs => frontOrder z.1 i)).comp
      ((measurable_pi_apply (s,j)).comp (measurable_snd.comp (ticket v)))

theorem snapshot_m (v : Vtx) (z : Layout.Snapshot) :
    Measurable (fun w => (layout w).snap v = z) := by
  have he : (fun w => (layout w).snap v = z) =
      (fun w => ∃ N : Bool → ℕ, rootChildCount w.1.1.1 v = N ∧
        (⟨N,Order.palm (N:=N) (flip w v) ((w.2 v.1 v.2).1 (N false))⟩ : Layout.Snapshot) = z) := by
    funext w
    apply propext
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    rintro ⟨_,rfl,h⟩
    exact h
  rw [he]
  apply Measurable.exists
  intro N
  have hn : Measurable (fun w : Space => rootChildCount w.1.1.1 v) :=
    Measurable.of_eval fun s => (rootChildCount_measurable v s).comp
      (measurable_fst.comp rooted.measurable)
  exact (hn.eq measurable_const).and ((measurable_of_countable
    (fun p : Bool × Fin (N false + 1) =>
      (⟨N,Order.palm (N:=N) p.1 p.2⟩ : Layout.Snapshot)=z)).comp
        ((sign_m v).prodMk ((measurable_pi_apply (N false)).comp (measurable_fst.comp (ticket v)))))

def book := Layout.extension layout rooted sign_m perm_m snapshot_m

#print axioms book
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

/- LawBook -/
/-! At the true planted root the three independent extra sign bits
coincide with the signs of its physical children. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.ER
set_option Elab.async false
set_option maxHeartbeats 320000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

theorem atRoot (w : Space) (i : Fin 3) :
    (layout w).clWord none i = signedActualEdgeReport 0 (literalClauseFront i w.1.1,w.1.2 i) := by
  have fs (s : Bool) : frameGauge (!s) true = s := by cases s <;> rfl
  have hi : decide (sceneIncoming w.1.1 (i,[])) = (literalEdgeBits (literalClauseFront i w.1.1)).2 := by
    simp only [sceneIncoming,receivedWarning,List.reverseRecOn_nil]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    fin_cases i <;> simp [rootReceives,Fin.forall_fin_succ,rootWarning,tripleMarkAt,literalEdgeBits,
      literalClauseFront,literalFront]
  have h₀ : warningRead (tripleMarkAt w.1.1.2 i) [] =
      (literalEdgeBits (literalClauseFront i w.1.1)).1 := by
    fin_cases i <;> rfl
  have hf : flip w (i,[]) = !(w.1.2 i) := by simp only [flip,List.reverseRecOn_nil]
  change (frameGauge (flip w (i,[])) true,(defaultSignedEdge 0).2.1,
      warningRead (tripleMarkAt w.1.1.2 i) [],decide (sceneIncoming w.1.1 (i,[]))) = _
  rw [hf,fs,h₀,hi]
  have he : (defaultSignedEdge 0).2.1 = (literalEdgeReport 0 (literalClauseFront i w.1.1)).1 := by
    funext k; fin_cases k; rfl
  rw [he]
  rfl

theorem atOrigin (w : Space) : book.table w [] = nativeMarked 0 w.1 := by
  change (layout w).code.read (layout w).nodes ((layout w).code.cc none) = _
  rw [Coding.read_c]
  change clause (Equiv.refl _) ((layout w).clWord none) = _
  rw [funext (atRoot w)]
  rfl

theorem check_m (t : Cyl) (a : Address) : Measurable (fun w => check (book.table w) t a) := by
  induction t generalizing a with
  | any => exact measurable_const (a:=True)
  | openWord k P T ih =>
    have hm := (measurable_pi_apply a).comp book.reads
    simp only [check]
    refine (((measurable_of_countable (fun p : Word => p.1.1)).comp hm).eq measurable_const).and ?_
    refine (((measurable_of_countable P).comp hm).eq measurable_const).and ?_
    refine Measurable.forall fun i => ?_
    exact ((measurable_of_countable (fun q : Word => i.val ≠ q.2.val)).comp hm).imp (ih i _)

def passes (p : Word) (T : Fin 3 → Cyl) :=
  {w : Space | nativeMarked 0 w.1 = p ∧ ∀ i, check (book.table w) (T i) [i.val]}

theorem passes_m (p : Word) (T : Fin 3 → Cyl) : MeasurableSet (passes p T) :=
  Measurable.setOf ((((nativeMarked_meas 0).comp measurable_fst).eq measurable_const).and
    (Measurable.forall fun i => check_m (T i) [i.val]))

def RootRule : Prop := ∀ (p : Word) (T : Fin 3 → Cyl) (G : Fin 3 → UnitProbe),
  (∀ i, Law (T i) false (G i)) →
    μ.real (passes p T) ≤ ∫ w, payment (gate p) G w ∂actualClauseSignedWordBase

theorem dominates (h : RootRule) : book.Dominated := by
  intro r p t hp ht _
  obtain ⟨T,hT,hf⟩ := physical_compile r p t hp ht
  refine ⟨T,hT,fun G hG => le_trans ?_ (h p T G hG)⟩
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨he,hk⟩ := hf (book.table w) hw
  exact ⟨(atOrigin w).symm.trans he,hk⟩

theorem physical_realization (h : RootRule) (p : Redraw.PriceOffer newDraw) :
    Boundary.Realization 0 := book.realization (dominates h) p
#print axioms physical_realization

end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
