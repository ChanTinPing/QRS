module

public import SATEnergyProjectiveTrajectory
public import SATEnergyProjectiveWarnings
@[expose] public section

/-!
# Conditional complete warning tapes on a fixed locally finite bare tree

The finite laws are the genuine locally selected warning laws. This
extends them on one common probability space, conditional on the
supplied bare degrees and one-step compatible cavity fields. It does
not yet assert measurability as those entire bare shapes vary.
-/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

section Finite
variable {X Y : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]

def probeMeasure (p : Probe.Law X) : Measure X :=
  ∑ a : X,ENNReal.ofReal (p.w a) • Measure.dirac a

theorem probeMeasure_apply (p : Probe.Law X) (s : Set X) :
    probeMeasure p s = ENNReal.ofReal (Probe.avg p (fun a => if a ∈ s then 1 else 0)) := by
  unfold probeMeasure Probe.avg
  rw [_root_.sum_apply,ENNReal.ofReal_sum_of_nonneg
    (fun a _ => mul_nonneg (p.nonneg a) (by split <;> norm_num))]
  apply sum_congr rfl
  intro a _
  rw [_root_.smul_apply,Measure.dirac_apply]
  by_cases h : a ∈ s <;> simp [h,Set.indicator]

instance (p : Probe.Law X) : IsProbabilityMeasure (probeMeasure p) := by
  constructor
  rw [probeMeasure_apply]
  simp

theorem probeMeasure_push (p : Probe.Law X) (f : X → Y) :
    Measure.map f (probeMeasure p) = probeMeasure (push p f) := by
  ext s hs
  rw [Measure.map_apply (Measurable.of_discrete) hs,probeMeasure_apply,probeMeasure_apply,avg_push]
  rfl
end Finite

section Marked
variable (degree : List ℕ → ℕ)
    (base : List ℕ → Probe.Law Bool)
    (ok : (a : List ℕ) → (Fin (degree a) → Bool) → Prop)
    (out : (a : List ℕ) → (Fin (degree a) → Bool) → Bool)

def allFalseTape : (d : ℕ) → (a : List ℕ) → BranchTape degree d a
  | 0,_ => false
  | n+1,a => (false,fun i => allFalseTape n (i.val::a))

instance (d : ℕ) (a : List ℕ) : Nonempty (BranchTape degree d a) := ⟨allFalseTape degree d a⟩

instance (d : ℕ) (a : List ℕ) : MeasurableSpace (BranchTape degree d a) := ⊤

instance (d : ℕ) (a : List ℕ) : DiscreteMeasurableSpace (BranchTape degree d a) :=
  ⟨fun _ => trivial⟩

def warningWindowMeasure (a : List ℕ) (d : ℕ) : Measure (BranchTape degree d a) :=
  probeMeasure (variableMark degree base ok out d a)

instance (a : List ℕ) (d : ℕ) : IsProbabilityMeasure (warningWindowMeasure degree base ok out a d) := by
  unfold warningWindowMeasure
  infer_instance

def wholeWarningLaw (a : List ℕ) : Measure ((d : ℕ) → BranchTape degree d a) :=
  projectiveTrajectory (warningWindowMeasure degree base ok out a) (fun d => eraseBranch degree d a)

instance (a : List ℕ) : IsProbabilityMeasure (wholeWarningLaw degree base ok out a) := by
  unfold wholeWarningLaw
  infer_instance

theorem warningWindow_projection (a : List ℕ) (d : ℕ)
    (compat : ∀ b, push (variableMark degree base ok out 1 b) (eraseBranch degree 0 b) = base b) :
    Measure.map (eraseBranch degree d a) (warningWindowMeasure degree base ok out a (d+1)) =
      warningWindowMeasure degree base ok out a d := by
  unfold warningWindowMeasure
  rw [probeMeasure_push,variableMark_projective degree base ok out compat]

theorem wholeWarningLaw_read (a : List ℕ)
    (compat : ∀ b, push (variableMark degree base ok out 1 b) (eraseBranch degree 0 b) = base b)
    (d : ℕ) :
    Measure.map (fun p : (n : ℕ) → BranchTape degree n a => p d) (wholeWarningLaw degree base ok out a) =
      warningWindowMeasure degree base ok out a d :=
  all_window_marginals (warningWindowMeasure degree base ok out a) (fun n => eraseBranch degree n a)
    (fun _ => Measurable.of_discrete) (fun n => warningWindow_projection degree base ok out a n compat) d

theorem wholeWarningLaw_coherent (a : List ℕ)
    (compat : ∀ b, push (variableMark degree base ok out 1 b) (eraseBranch degree 0 b) = base b) :
    ∀ᵐ p ∂wholeWarningLaw degree base ok out a,∀ d, p d = eraseBranch degree d a (p (d+1)) :=
  all_windows_cohere (warningWindowMeasure degree base ok out a) (fun d => eraseBranch degree d a)
    (fun _ => Measurable.of_discrete) (fun n => warningWindow_projection degree base ok out a n compat)
end Marked

#print axioms probeMeasure_apply
#print axioms probeMeasure_push
#print axioms wholeWarningLaw_read
#print axioms wholeWarningLaw_coherent
end Response.SATModel.EnergyBridge