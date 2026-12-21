module

public import SATReverseMixingKL
public import SATReverseLiveWordReply
@[expose] public section

noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
variable {Γ : SignedReports d}

structure FullReader (Γ : SignedReports d) where
  F : Bool → PortReader d
  meas : ∀ s m signs i, Measurable (F s m signs i)
  cost : ∀ s j, signedActualEdgeLaw d {j} ≠ 0 →
    posteriorPortTilt (Γ s : Measure _) j =
      Measure.sum fun p : SignalPort d => actualDraw s j {p} •
        (tiltedInputs Γ s p).map (F s p.1.1 (publicSigns s p.1) p.2)

theorem CountableFixed.has_reader (h : CountableFixed d Γ) : Nonempty (FullReader Γ) := by
  choose f hm hr using h.read
  exact ⟨⟨f,hm,hr⟩⟩

namespace FullReader
variable (E : FullReader Γ)

def readChildren (s : Bool) (p : SignalPort d)
    (M : OtherSlots p.2→ProbabilityMeasure (Output d)) : Measure (Output d) :=
  (Measure.pi fun k => (M k : Measure _)).map (E.F s p.1.1 (publicSigns s p.1) p.2)

instance readChildren_prob (s : Bool) (p : SignalPort d)
    (M : OtherSlots p.2→ProbabilityMeasure (Output d)) : IsProbabilityMeasure (E.readChildren s p M) :=
  (Measure.isProbabilityMeasure_map_iff (E.meas s p.1.1 (publicSigns s p.1) p.2).aemeasurable).mpr
    inferInstance

def realInputs (h : CountableFixed d Γ) (s : Bool) (p : SignalPort d)
    (k : OtherSlots p.2) := h.reply (!s) (p.1.2 k.val)

def trueRead (h : CountableFixed d Γ) (s : Bool) (p : SignalPort d) :=
  E.readChildren s p (realInputs h s p)

instance trueRead_prob (h : CountableFixed d Γ) (s : Bool) (p : SignalPort d) :
    IsProbabilityMeasure (E.trueRead h s p) := readChildren_prob _ _ _ _

theorem fixed_reply (h : CountableFixed d Γ) (s : Bool) (ha : Live a) :
    (h.reply s a : Measure _) = fromCountable (E.trueRead h s) ∘ₘ actualDraw s a := by
  rw [h.reply_live s ha,E.cost s a ha.edgeLaw,fromCountable_apply]
  apply congrArg Measure.sum
  funext p
  by_cases hp : actualDraw s a {p}=0
  · rw [hp,zero_smul,zero_smul]
  · unfold trueRead readChildren realInputs
    rw [h.reply_pi s ha p hp]

def tagOf (s : Bool) (p : SignalPort d) (k : OtherSlots p.2) : RouteDigit :=
  backTag s (fun l=>(p.1.2 l).1) p.2 k.val

abbrev Survey (d : ℕ) := List RouteDigit → Bool → SignedLiteralEdgeReport d → ProbabilityMeasure (Output d)

def nextRead (H : Survey d) (v : List RouteDigit) (s : Bool) (p : SignalPort d) :=
  E.readChildren s p (fun k=>H (tagOf s p k::v) (!s) (p.1.2 k.val))

instance nextRead_prob (H : Survey d) (v : List RouteDigit) (s : Bool) (p : SignalPort d) :
    IsProbabilityMeasure (E.nextRead H v s p) := readChildren_prob _ _ _ _

def compareReply (h : CountableFixed d Γ) : ℕ → Survey d
  | 0,_,s,a => h.reply s a
  | r+1,v,s,a => ⟨fromCountable (E.nextRead (compareReply h r) v s) ∘ₘ routedWordLaw d v s a,
    inferInstance⟩

#print axioms fixed_reply
end FullReader
end Response.SATModel.ReverseReport
