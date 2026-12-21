module

public import SATReverseActualWordPaths
public import SATEnergyWordPortContinuation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
@[expose] public section

/-! The actual continuation at a sampled word and its marked occurrence,
before choosing one physical example of the common socket law. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

def WordTurn.entryRead {a b : J} (w : WordTurn J a b) : AtWordPort J :=
  ⟨w.word,w.entry⟩

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem WordTurn.entryRead_label {a b : J} (w : WordTurn J a b) :
    atPortLabel w.entryRead=a := w.from_eq

omit [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J] in
theorem WordTurn.entryRead_ne_default {a b : J} (w : WordTurn J a b) :
    w.entryRead≠defaultWordPort a := by
  intro h
  have hw := congrArg (fun p : AtWordPort J=>p.1.1) h
  change w.word.1=1 at hw
  have hF : ∀ i j : Fin w.word.1,i=j := by
    rw [hw]
    intro i j
    exact Subsingleton.elim i j
  exact w.distinct (hF w.entry w.exit)

theorem WordTurn.actual_sampler_mass {a b : J} (W : ActualWordSides J) (w : WordTurn J a b) :
    markContinuation (W.law w.side) a {w.entryRead}=w.conditionalMass W := by
  by_cases ha : (wordSocketLaw (W.law w.side)) {a}=0
  · have hNot : defaultWordPort a ∉ ({w.entryRead} : Set (AtWordPort J)) :=
      fun h=>w.entryRead_ne_default (mem_singleton_iff.mp h).symm
    rw [markContinuation,ite_eq_left ha,Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem hNot]
    have hp : W.portMass a=0 := by rw [W.same w.side] at ha; exact ha
    have hw := wordTurn_mass_identity W w
    rw [hp,zero_mul] at hw
    rw [WordTurn.conditionalMass,hp,← hw,ENNReal.zero_div]
  · rw [markContinuation_mass _ _ ha]
    have hEq : atPortLabel w.entryRead=a := w.entryRead_label
    rw [ite_eq_left hEq,W.same w.side]
    rfl

def WordPath.actualSamplerMass (W : ActualWordSides J) {a b : J} : WordPath J a b→ℝ≥0∞
  | .nil _ => 1
  | .cons u p => markContinuation (W.law u.side) (atPortLabel u.entryRead) {u.entryRead} * p.actualSamplerMass W

theorem WordPath.actualSamplerMass_eq {a b : J} (W : ActualWordSides J) (p : WordPath J a b) :
    p.actualSamplerMass W=p.mass W := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    rw [WordPath.actualSamplerMass,WordPath.mass,WordTurn.entryRead_label,WordTurn.actual_sampler_mass,ih]


abbrev MarkedAt (a : J) := {q : AtWordPort J // atPortLabel q=a}
abbrev OtherOccurrence (q : AtWordPort J) := {p : Fin q.1.1 // p≠q.2}

def actualTurnAtPort {a : J} (side : Bool) (q : MarkedAt a) (j : OtherOccurrence q.val) :
    WordTurn J a (q.val.1.2 j.val) :=
  ⟨side,q.val.1,q.val.2,j.val,j.property.symm,q.property,rfl⟩

def actualTurnEquiv (a : J) (side : Bool) :
    (Σ q : MarkedAt a,OtherOccurrence q.val) ≃ (Σ b : J,{t : WordTurn J a b // t.side=side}) where
  toFun p := ⟨p.1.val.1.2 p.2.val,actualTurnAtPort side p.1 p.2,rfl⟩
  invFun p := ⟨⟨p.2.val.entryRead,p.2.val.entryRead_label⟩,p.2.val.exit,p.2.val.distinct.symm⟩
  left_inv p := by rcases p with ⟨⟨⟨w,i⟩,he⟩,⟨j,hj⟩⟩; rfl
  right_inv p := by
    rcases p with ⟨b,⟨⟨k,w,i,j,hij,ha,hb⟩,hs⟩⟩
    subst b
    change k=side at hs
    subst k
    rfl

def sendFromWord {a : J} (side : Bool) (F : ∀ b,WordTurn J a b→ℝ≥0∞)
    (q : AtWordPort J) : ℝ≥0∞ :=
  if h : atPortLabel q=a then ∑' j : OtherOccurrence q,F _ (actualTurnAtPort side ⟨q,h⟩ j)
  else 0

theorem actualWordOnwardTurn_read {a : J} (W : ActualWordSides J) (side : Bool)
    (F : ∀ b,WordTurn J a b→ℝ≥0∞) :
    (∫⁻ q,sendFromWord side F q ∂markContinuation (W.law side) a) =
      ∑' b : J,∑' t : {t : WordTurn J a b // t.side=side},t.val.conditionalMass W*F b t.val := by
  let μ := markContinuation (W.law side) a
  rw [lintegral_countable']
  let G := fun q : AtWordPort J=>sendFromWord side F q * μ {q}
  change (∑' q,G q)=_
  have zeroProof (q : AtWordPort J) (hq : atPortLabel q≠a) : G q=0 := by
    simp [G,sendFromWord,hq]
  have hSupp : Function.support G ⊆ {q : AtWordPort J | atPortLabel q = a} := by
    intro q hq
    change atPortLabel q = a
    by_contra hn
    exact hq (zeroProof q hn)
  have e : (∑' q,G q)=∑' q : MarkedAt a,G q.val :=
    (tsum_subtype_eq_of_support_subset hSupp).symm
  rw [e]
  have hSum (q : MarkedAt a) :
      G q.val=∑' j : OtherOccurrence q.val, μ {q.val}*F _ (actualTurnAtPort side q j) := by
    unfold G sendFromWord
    rw [dite_eq_left q.property,ENNReal.tsum_mul_left,mul_comm]
  calc
    (∑' q : MarkedAt a,G q.val) = ∑' q : MarkedAt a,∑' j : OtherOccurrence q.val,
        μ {q.val}*F _ (actualTurnAtPort side q j) := tsum_congr hSum
    _ = ∑' p : (Σ q : MarkedAt a,OtherOccurrence q.val),
        μ {p.1.val}*F _ (actualTurnAtPort side p.1 p.2) :=
      ((_root_.tsum_sigma' (α := ENNReal)) (fun p : (Σ q : MarkedAt a,OtherOccurrence q.val) =>
        μ {p.1.val}*F _ (actualTurnAtPort side p.1 p.2))).symm
    _ = ∑' p : (Σ b : J,{t : WordTurn J a b // t.side=side}),
        p.2.val.conditionalMass W*F p.1 p.2.val := by
      rw [← (actualTurnEquiv a side).tsum_eq]
      apply tsum_congr
      intro p
      rcases p with ⟨q,j⟩
      change markContinuation (W.law side) a {q.val}*F _ (actualTurnAtPort side q j) =
        (actualTurnAtPort side q j).conditionalMass W*F _ (actualTurnAtPort side q j)
      rw [← WordTurn.actual_sampler_mass]
      cases q
      rfl
    _ = _ := (_root_.tsum_sigma' (α := ENNReal)) (fun p : (Σ b : J,{t : WordTurn J a b // t.side=side})=>
      p.2.val.conditionalMass W*F p.1 p.2.val)

#print axioms actualWordOnwardTurn_read

#print axioms WordTurn.actual_sampler_mass
end Response.SATModel.ReverseReport

