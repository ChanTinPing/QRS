module

public import SATEnergyCountableFixed
public import SATReverseEntropyReadout
public import SATReverseProjectedWordLaw
@[expose] public section

/-! Countable fixed replies in the original direction. A tilt has
to be a probability on the genuine socket support. Elsewhere we use
the unconditioned posterior measure to keep the comparison total. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
abbrev Output (d : ℕ) := CompactPosterior (SignedLiteralEdgeReport d)
abbrev Live (a : SignedLiteralEdgeReport d) := (nativeLiteralWordSides d).portMass a ≠ 0

theorem Live.edgeLaw (h : Live a) : signedActualEdgeLaw d {a} ≠ 0 := by
  intro h0
  apply h
  change realSignedSocketIntensity d {a} = 0
  rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,h0,mul_zero]

abbrev actualDraw (s : Bool) (a : SignedLiteralEdgeReport d) :=
  markContinuation ((nativeLiteralWordSides d).law s) a

instance actualDraw_prob (s : Bool) (a : SignedLiteralEdgeReport d) : IsProbabilityMeasure (actualDraw s a) := by
  let W := nativeLiteralWordSides d
  let _ : IsFiniteMeasure (wordSocketLaw (W.law s)) := (W.same s).symm ▸ W.finitePorts
  exact markContinuation_probability (W.law s) a

theorem live_all (s : Bool) (ha : Live a) (p : SignalPort d) (hp : actualDraw s a {p}≠0)
    (i : Fin p.1.1) : Live (p.1.2 i) := by
  let W := nativeLiteralWordSides d
  have hw : wordSocketLaw (W.law s) {a} ≠ 0 := by rw [W.same s]; exact ha
  change markContinuation (W.law s) a {p}≠0 at hp
  rw [markContinuation_mass _ _ hw] at hp
  have hP : W.law s {p.1} ≠ 0 := by
    intro hW
    simp only [hW,ENNReal.zero_div,ite_self,ne_eq,not_true_eq_false] at hp
  change W.ports {p.1.2 i} ≠ 0
  rw [← W.same s]
  intro he
  exact hP (le_antisymm ((wordMass_le_actualSocket _ _ _).trans_eq he) bot_le)

variable {Γ : SignedReports d}

def CountableFixed.reply (h : CountableFixed d Γ) (s : Bool) (a : SignedLiteralEdgeReport d) :
    ProbabilityMeasure (Output d) :=
  if ha : Live a then (⟨posteriorPortTilt (Γ s : Measure _) a,posteriorPortTilt_probability _ a
    (by rw [h.bary]; exact ha.edgeLaw)⟩ : ProbabilityMeasure (Output d)) else Γ s

theorem CountableFixed.reply_live (h : CountableFixed d Γ) (s : Bool) (ha : Live a) :
    (h.reply s a : Measure _) = posteriorPortTilt (Γ s : Measure _) a := by
  have eq : h.reply s a = (⟨posteriorPortTilt (Γ s : Measure _) a,posteriorPortTilt_probability _ a
    (by rw [h.bary]; exact ha.edgeLaw)⟩ : ProbabilityMeasure (Output d)) := by
    unfold reply
    exact dite_eq_left ha
  rw [eq]
  rfl

theorem CountableFixed.reply_pi (h : CountableFixed d Γ) (s : Bool) (ha : Live a)
    (p : SignalPort d) (hp : actualDraw s a {p}≠0) :
    Measure.pi (fun k : OtherSlots p.2=>(h.reply (!s) (p.1.2 k.val) : Measure _)) =
      tiltedInputs Γ s p := by
  exact congrArg (fun M : OtherSlots p.2→Measure (Output d)=>Measure.pi M)
    (funext fun k=>h.reply_live _ (live_all s ha p hp k.val))

#print axioms CountableFixed.reply_pi
end Response.SATModel.ReverseReport
