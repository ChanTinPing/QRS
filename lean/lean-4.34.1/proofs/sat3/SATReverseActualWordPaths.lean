module

public import SATEnergySplitHighDegreeWords
@[expose] public section

/-! Exact path reversal on the original countable port words.
Each turn keeps the whole word and the two literal distinct slots,
so sharing the same colour at multiple positions loses nothing.
The two word measures must have the same actual socket law. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory Filter Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

theorem wordMass_le_actualSocket
    (ν : Measure (CountedReport J)) (w : CountedReport J) (i : Fin w.1) :
    ν {w} ≤ wordSocketLaw ν {w.2 i} := by
  have hK (u : CountedReport J) : MeasurableSet ({u} : Set (CountedReport J)) := by
    let _ : MeasurableSingletonClass (CountedReport J) := countedReport_singleton
    exact measurableSet_singleton _
  have hK1 : 1≤wordSocketKernel w {w.2 i} := by
    unfold wordSocketKernel
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    exact (Measure.dirac_apply_of_mem (show w.2 i∈({w.2 i}:Set J) from by simp)).symm.le.trans
      (_root_.le_tsum (α := ENNReal) (f:=fun j : Fin w.1 => (Measure.dirac (w.2 j)) {w.2 i}) i)
  unfold wordSocketLaw
  rw [Measure.bind_apply (measurableSet_singleton _) wordSocketKernel_measurable.aemeasurable]
  calc
    _ = ∫⁻ _x in {w},(1:ℝ≥0∞) ∂ν := by simp
    _ ≤ ∫⁻ x in {w},wordSocketKernel x {w.2 i} ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hK w) (μ:=ν)] with u hu
        exact (mem_singleton_iff.mp hu).symm ▸ hK1
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

structure ActualWordSides (J : Type) [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] where
  law : Bool→Measure (CountedReport J)
  ports : Measure J
  same : ∀ d,wordSocketLaw (law d)=ports
  finitePorts : IsFiniteMeasure ports

def ActualWordSides.portMass (W : ActualWordSides J) (a : J) : ℝ≥0∞ := W.ports {a}

structure WordTurn (J : Type) (a b : J) where
  side : Bool
  word : CountedReport J
  entry : Fin word.1
  exit : Fin word.1
  distinct : entry≠exit
  from_eq : word.2 entry=a
  to_eq : word.2 exit=b

def WordTurn.reverse {a b : J} (w : WordTurn J a b) : WordTurn J b a :=
  ⟨w.side,w.word,w.exit,w.entry,w.distinct.symm,w.to_eq,w.from_eq⟩

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
@[simp] theorem WordTurn.reverse_reverse {a b : J} (w : WordTurn J a b) :
    w.reverse.reverse=w := by cases w; rfl

def WordTurn.conditionalMass {a b : J} (W : ActualWordSides J) (w : WordTurn J a b) : ℝ≥0∞ :=
  (W.law w.side) {w.word} / W.portMass a

theorem wordTurn_mass_identity {a b : J} (W : ActualWordSides J) (w : WordTurn J a b) :
    W.portMass a * w.conditionalMass W = (W.law w.side) {w.word} := by
  let p := W.portMass a
  let e := (W.law w.side) {w.word}
  have hEP : e≤p := by
    change (W.law w.side) {w.word} ≤ W.ports {a}
    calc _ ≤ wordSocketLaw (W.law w.side) {w.word.2 w.entry} := wordMass_le_actualSocket _ _ _
         _ = _ := by rw [W.same w.side,congrArg (fun q : J => W.ports {q}) w.from_eq]
  let : IsFiniteMeasure W.ports := W.finitePorts
  have hF : p≠∞ := measure_ne_top _ _
  change p*(e/p)=e
  by_cases h : p=0
  · have h0 : e=0 := le_antisymm (hEP.trans_eq h) bot_le
    simp [h0,h]
  · rw [div_eq_mul_inv,mul_left_comm,ENNReal.mul_inv_cancel h hF,mul_one]

theorem wordTurn_reversal {a b : J} (W : ActualWordSides J) (w : WordTurn J a b) :
    W.portMass a * w.conditionalMass W = W.portMass b * w.reverse.conditionalMass W := by
  rw [wordTurn_mass_identity,wordTurn_mass_identity]
  rfl

inductive WordPath (J : Type) : J→J→Type _
  | nil (a : J) : WordPath J a a
  | cons {a b c : J} (turn : WordTurn J a b) (tail : WordPath J b c) : WordPath J a c

def WordPath.snoc {a b c : J} : WordPath J a b→WordTurn J b c→WordPath J a c
  | .nil _,u => .cons u (.nil _)
  | .cons u rest,v => .cons u (rest.snoc v)

def WordPath.reverse {a b : J} : WordPath J a b→WordPath J b a
  | .nil _ => .nil _
  | .cons u rest => rest.reverse.snoc u.reverse

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem WordPath.reverse_snoc {a b c : J} (p : WordPath J a b) (u : WordTurn J b c) :
    (p.snoc u).reverse=.cons u.reverse p.reverse := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    change ((p.snoc u).reverse.snoc v.reverse)=_
    rw [ih]
    rfl

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
@[simp] theorem WordPath.reverse_reverse {a b : J} (p : WordPath J a b) :
    p.reverse.reverse=p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    change (p.reverse.snoc u.reverse).reverse=_
    rw [WordPath.reverse_snoc,WordTurn.reverse_reverse,ih]

def WordPath.mass (W : ActualWordSides J) {a b : J} : WordPath J a b→ℝ≥0∞
  | .nil _ => 1
  | .cons u p => u.conditionalMass W * p.mass W

theorem WordPath.snoc_mass {a b c : J} (W : ActualWordSides J) (p : WordPath J a b)
    (u : WordTurn J b c) : (p.snoc u).mass W=p.mass W * u.conditionalMass W := by
  induction p with
  | nil => simp [WordPath.snoc,WordPath.mass]
  | cons v p ih =>
    change v.conditionalMass W*(p.snoc u).mass W=(v.conditionalMass W*p.mass W)*u.conditionalMass W
    rw [ih,mul_assoc]

theorem wordPath_reversal {a b : J} (W : ActualWordSides J) (p : WordPath J a b) :
    W.portMass a * p.mass W = W.portMass b * p.reverse.mass W := by
  induction p with
  | nil => rfl
  | @cons a c b u p ih =>
    change W.portMass a * (u.conditionalMass W*p.mass W) =
      W.portMass b * (p.reverse.snoc u.reverse).mass W
    rw [← mul_assoc,wordTurn_reversal,WordPath.snoc_mass]
    calc
      _ = (W.portMass c*p.mass W)*u.reverse.conditionalMass W := by ac_rfl
      _ = _ := by rw [ih,mul_assoc]


def WordPath.reverseEquiv (a b : J) : WordPath J a b ≃ WordPath J b a :=
  ⟨WordPath.reverse,WordPath.reverse,WordPath.reverse_reverse,WordPath.reverse_reverse⟩

theorem wordPath_reversal_sum {a b : J} (W : ActualWordSides J)
    (cost : WordPath J a b→ℝ≥0∞) :
    (∑' p : WordPath J a b, W.portMass a*p.mass W*cost p) =
      ∑' q : WordPath J b a, W.portMass b*q.mass W*cost q.reverse := by
  rw [← (WordPath.reverseEquiv a b).tsum_eq]
  refine tsum_congr (fun p => ?_)
  change W.portMass a*p.mass W*cost p =
    W.portMass b*p.reverse.mass W*cost p.reverse.reverse
  rw [WordPath.reverse_reverse,wordPath_reversal]

#print axioms wordPath_reversal_sum
#print axioms wordMass_le_actualSocket
#print axioms wordPath_reversal
#print axioms WordPath.reverse_reverse
end Response.SATModel.ReverseReport

