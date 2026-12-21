module

public import SATEnergyWordPortDisintegrate
@[expose] public section

/-! Countable exact word sampler for each fixed cylinder. The incoming
occurrence is read, then excluded from the children; equal colours at
different addresses remain different fresh queries. A cylinder declares
the first degree and has one test per ordered physical position. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set Finset
namespace Response.SATModel.EnergyBridge

variable {X Y : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]

inductive WordCylinder (X : Type)
  | any
  | openWord (arity : ℕ) (accept : AtWordPort X→Bool) (children : Fin arity→WordCylinder X)

def WordCylinder.pull (f : Y→X) : WordCylinder X→WordCylinder Y
  | .any => .any
  | .openWord k P kids => .openWord k (P ∘ projectWordPort f) (fun j=> (kids j).pull f)

def wordCylinderRead (ν : Bool→Measure (CountedReport X)) :
    WordCylinder X→Bool→X→ℝ≥0∞
  | .any,_,_ => 1
  | .openWord k P kids,s,a =>
    ∫⁻ p, if h : p.1.1=k then
      if P p then ∏ j ∈ univ.erase (Fin.cast h p.2),
        wordCylinderRead ν (kids j) (!s) (p.1.2 (Fin.cast h.symm j))
      else 0
    else 0 ∂markContinuation (ν s) a

omit [Countable X] [MeasurableSingletonClass X] in
theorem wordCylinderRead_any (ν : Bool→Measure (CountedReport X)) (s : Bool) (a : X) :
    wordCylinderRead ν .any s a=1 := rfl

theorem wordCylinderRead_le_one (ν : Bool→Measure (CountedReport X))
    (hf : ∀ s,IsFiniteMeasure (wordSocketLaw (ν s))) (T : WordCylinder X) (s : Bool) (a : X) :
    wordCylinderRead ν T s a ≤ 1 := by
  induction T generalizing s a with
  | any => exact le_rfl
  | openWord k P kids ih =>
    let _ : IsFiniteMeasure (wordSocketLaw (ν s)) := hf s
    let _ : IsProbabilityMeasure (markContinuation (ν s) a) := markContinuation_probability (ν s) a
    rw [wordCylinderRead]
    have h1 : (∫⁻ _p, (1:ℝ≥0∞) ∂markContinuation (ν s) a)=1 :=
      lintegral_one.trans measure_univ
    refine (lintegral_mono (g:=fun _ => (1:ℝ≥0∞)) (fun p => ?_)).trans_eq h1
    split
    · split
      · exact Finset.prod_le_one (fun j _=>ih j _ _)
      · exact zero_le_one
    · exact zero_le_one

#print axioms wordCylinderRead_le_one
end Response.SATModel.EnergyBridge
