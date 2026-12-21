module

public import ERResidualOutput
@[expose] public section

/-! Forget private tape coordinates after retaining every physical
letter. A joint-law comparison on the original tape may thus be
read back on the smaller space of letters. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins


section
variable {O W V : Type} [Fintype O] [Fintype W] [Fintype V]
    (J : Probe.Law (O × W)) (letters : W → V)

def letterJoint := push J (fun x => (x.1,letters x.2))

theorem letter_projection :
    Presents (letterJoint J letters) (observeJoint J) id
      (fun o => push (hiddenAfter J o) letters) := by
  intro f
  rw [letterJoint,avg_push]
  simp only [id_eq,avg_push]
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [mul_sum,← mul_assoc,ownJoint_weight]

theorem read_letters (f : O → Probe.Law V → ℝ) :
    avg (observeJoint (letterJoint J letters))
      (fun o => f o (hiddenAfter (letterJoint J letters) o)) =
      avg (observeJoint J) (fun o => f o (push (hiddenAfter J o) letters)) :=
  read_presentation _ _ _ _ Function.injective_id (letter_projection J letters) f
end


variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]


def letterChannel (H : ℕ) [NeZero H] (o : PhysicalRecord T Y S A)
    (q : Probe.Law (S → A)) : Channel A :=
  jointChannel (graphDraw H) (fun _ => q) (fun _ s w => w s) o

omit [Nonempty S] [Fintype Y] [Nonempty A] [NeZero H] [NeZero T] in
theorem letter_at (q : Probe.Law Z₀) (s : S) :
    push (push q b.words) (fun w => w s) = push q (fun z => b.words z s) := by
  apply law_ext
  intro f
  rw [avg_push,avg_push,avg_push]

omit [NeZero T] [Fintype Y] [Nonempty A] in
theorem letter_channel (o : PhysicalRecord T Y S A) (q : Probe.Law Z₀) :
    letterChannel T H o (push q b.words) = graphChannel b o q := by
  apply momentRead_ext
  intro a
  simp only [letterChannel,graphChannel,momentRead,jointChannel,atoms_read]
  apply congrArg (avg _)
  funext s
  rw [letter_at]

def letterRead (H : ℕ) [NeZero H] (s : S) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    (o : PhysicalRecord T Y S A) (q : Probe.Law (S → A)) :=
  clippedMonomial a (push q (fun w => w s)).w * g (letterChannel T H o q) -
    f (letterChannel T H o q)

omit [NeZero T] [Nonempty A] in
theorem output_on_letters (s : S) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    (J : Probe.Law (PhysicalRecord T Y S A × Z₀)) :
    outputDifference b T s a g f J =
      avg (observeJoint (letterJoint J b.words))
        (fun o => letterRead T H s a g f o (hiddenAfter (letterJoint J b.words) o)) := by
  rw [read_letters J b.words (letterRead T H s a g f),outputDifference,← Reverse.avg_sub]
  apply congrArg (avg _)
  funext o
  rw [letterRead,letter_channel,letter_at]
  rfl

#print axioms output_on_letters
#print axioms letter_channel
#print axioms read_letters
end Response.ERLower.Macro
