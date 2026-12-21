module

public import ERResidualPhysicalBranch
public import ERReportActualD2
@[expose] public section

/-! Project the true and guarded D2 outputs to their physical letters. -/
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

open Response.SATGraph.Pairing Response.Observation
variable [Nonempty A] {l k : ℕ} {d : ℝ}


section
variable {X V : Type} [Fintype X] [Fintype V]

theorem projection_l1 (p q : Probe.Law X) (f : X → V) :
    posteriorL1 (push p f) (push q f) ≤ posteriorL1 p q := by
  apply l1_of_bounded_tests
  intro F hF
  rw [avg_push,avg_push]
  unfold avg posteriorL1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hF _)
end

variable {Z₀ Y S D : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {m t h H : ℕ} {rev : A → A}
    (b : SingleStage rev Z₀ Y S (m+t) h H)
    (T : ℕ) [NeZero T] (R : Finset S) (r : S) (hr : r ∈ R)

def fromTape (P : Probe.Law (ActualPinnedPhysical T Z₀ Y S A)) :=
  push P (fun x => (x.2,b.words x.1))

theorem nomination_project (tag : S → Y → D) (τ : D) :
    letterNomination b T tag r τ =
      fromTape b T (actualTypedBranchEmit b tag
        (fun x _ => actualPinnedStageEmission b T (b.raw x) (b.state x)) (r,τ)) := by
  apply law_ext
  intro f
  simp only [letterNomination,physicalJoint,letterJoint,fromTape,actualTypedBranchEmit,avg_push]
  rfl

variable [Nonempty (OldSlots R)]

def guardedTape (V : Z₀ → Prop) (a : ℝ) :=
  let q := prefixLaw (after b.q (keep V)) b.requests m
  let E := oldBandEvent (rev:=rev) R b.words b.requests a
  mix (after q (keep E))
    (trueShortReattachKernel b R r hr (oldPinnedStageEmission b R T)
      (fun z _ => oldPinnedStageEmission b R T z (blank rev (b.words z))))

def guardedLetters (V : Z₀ → Prop) (a : ℝ) :=
  fromTape b T (guardedTape b T R r hr V a)

#print axioms nomination_project
#print axioms projection_l1
end Response.ERLower.Macro
