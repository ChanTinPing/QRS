module

public import ERReportTypedSplice
public import ERReportHistory
public import ERReportCommonPins
@[expose] public section

/-! A concrete D2 output: keep the original hidden tape, visible public
macro label, whole physical graph, and literal true pin transcript at
the actual uniform depth. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A Z Y L U : Type} [Fintype S] [Fintype A] [Fintype Z] [Fintype Y]
  [Nonempty S] [Nonempty A]
  {rev : A → A} {m h H : ℕ}
  (B : SingleStage rev Z Y S m h H)

abbrev ActualPinnedPhysical (T : ℕ) (Z Y S A : Type) :=
  Z × (Y × Graph S × ActualPins T S A)

def actualStagePins (T : ℕ) [NeZero T] (z : Z) : Probe.Law (ActualPins T S A) :=
  stacked (Probe.uniform (Fin T))
    (fun t => pins (Probe.uniform (S × A)) (Tables.colour B.words) t.val z)

def actualPinnedStageEmission (T : ℕ) [NeZero T] (z : Z) (P : Pairing rev (B.words z)) :
    Probe.Law (ActualPinnedPhysical T Z Y S A) :=
  push (actualStagePins B T z) (fun a => (z,B.label z,P.adj,a))

def oldStagePins (R : Finset S) [Nonempty (OldSlots R)] (T : ℕ) [NeZero T] (z : Z) :
    Probe.Law (ActualPins T S A) :=
  stacked (Probe.uniform (Fin T)) (fun t =>
    push (iid (Probe.uniform (OldSlots R × A)) (Fin t.val))
      (fun a j => pinEncoding (B.words z) (keepAddress R (a j))))

def oldPinnedStageEmission (R : Finset S) [Nonempty (OldSlots R)] (T : ℕ) [NeZero T]
    (z : Z) (P : Pairing rev (B.words z)) : Probe.Law (ActualPinnedPhysical T Z Y S A) :=
  push (oldStagePins B R T z) (fun a => (z,B.label z,P.adj,a))

/-- Under the actual original stage, this emission is the joint law of
the real posterior row's hidden tape and the real report-depth pins.
No reconstruction of an unordered request list is needed to obtain
the same complete visible record and physical hidden word. -/
theorem actual_pinned_emit_original [Fintype L] [Fintype U] [NeZero H]
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
    (T : ℕ) [NeZero T] (F : ActualPinnedPhysical T Z Y S A → ℝ) :
    avg (SATGraph.mix B.original
        (fun x => actualPinnedStageEmission B T (B.raw x) (B.state x))) F =
      avg B.rowLaw (fun y =>
        let M := B.physical_window y u star layout
        avg M.base (fun x =>
          avg (stacked (Probe.uniform (Fin T))
            (fun t => pins (Probe.uniform (S × A)) M.window.query t.val x))
            (fun a => F (B.raw x.val,y.val.1,y.val.2,a)))) := by
  rw [SATGraph.avg_mix]
  simp only [actualPinnedStageEmission,avg_push]
  have ex := B.actual_row_average (fun y x =>
    avg (actualStagePins B T (B.raw x))
      (fun a => F (B.raw x,y.1,y.2,a)))
  change (avg B.original fun w => avg (actualStagePins B T (B.raw w))
    (fun a => F (B.raw w,(B.seen w).1,(B.seen w).2,a))) = _
  rw [← ex]
  apply congrArg (avg B.rowLaw)
  funext y
  let M := B.physical_window y u star layout
  change (avg M.base (fun x => avg (actualStagePins B T (B.raw x.val))
    (fun a => F (B.raw x.val,y.val.1,y.val.2,a)))) = _
  apply congrArg (avg M.base)
  funext x
  rw [actualStagePins,avg_stacked,avg_stacked]
  apply congrArg (avg (Probe.uniform (Fin T)))
  funext t
  change avg (pins (Probe.uniform (S × A)) (Tables.colour B.words) t.val (B.raw x.val)) _ =
    avg (pins (Probe.uniform (S × A)) (Tables.colour M.words) t.val x) _
  rw [deterministic_colour_pins,deterministic_colour_pins]
  rfl

private theorem paired_stage_pin_test (R : Finset S) [Nonempty (OldSlots R)]
    (w : S → A) (t : ℕ) (g : (Fin t → (S × A) × Bool) → ℝ)
    (hg : ∀ a, |g a| ≤ 1) :
    |avg (iid (Probe.uniform (S × A)) (Fin t)) (fun a => g (pinEncoding w ∘ a)) -
        avg (iid (Probe.uniform (OldSlots R × A)) (Fin t))
          (fun a => g (fun j => pinEncoding w (keepAddress R (a j))))| ≤
      2*(t:ℝ)*(R.card:ℝ)/Fintype.card S := by
  let q := iid (pairedAddress (A:=A) R) (Fin t)
  have m := paired_pin_lists (A:=A) R t
  rw [← m.1,← m.2,avg_push,avg_push]
  refine (abs_avg_sub q _ _).trans ?_
  have pt (a : Fin t → (S × A) × (OldSlots R × A)) :
      |g (fun j => pinEncoding w (a j).1) -
          g (fun j => pinEncoding w (keepAddress R (a j).2))| ≤
        2 * (if (fun j => pinEncoding w (a j).1) =
          (fun j => pinEncoding w (keepAddress R (a j).2)) then (0:ℝ) else 1) := by
    split
    · rename_i he
      rw [he,sub_self,abs_zero,mul_zero]
    · simp only [mul_one]
      have a₁ := hg (fun j => pinEncoding w (a j).1)
      have a₂ := hg (fun j => pinEncoding w (keepAddress R (a j).2))
      exact (abs_sub _ _).trans (by linarith only [a₁,a₂])
  refine (Probe.mono q pt).trans ?_
  rw [Probe.scale]
  exact (mul_le_mul_of_nonneg_left (common_truthful_pin_loss R w t) (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 550000 in
theorem actual_old_pin_emission (R : Finset S) [Nonempty (OldSlots R)]
    (T : ℕ) [NeZero T] (z : Z) (P : Pairing rev (B.words z)) :
    posteriorL1 (actualPinnedStageEmission B T z P) (oldPinnedStageEmission B R T z P) ≤
      2*(T:ℝ)*(R.card:ℝ)/Fintype.card S := by
  apply l1_of_bounded_tests
  intro F hF
  unfold actualPinnedStageEmission oldPinnedStageEmission
  rw [avg_push,avg_push,actualStagePins,oldStagePins,avg_stacked,avg_stacked]
  refine (abs_avg_sub (Probe.uniform (Fin T)) _ _).trans ?_
  refine (Probe.mono _ (g := fun _ => 2*(T:ℝ)*(R.card:ℝ)/Fintype.card S) ?_).trans_eq
    (avg_const _ _)
  intro t
  have e := deterministic_colour_pins (W:=Z) B.words z t.val
  rw [e,avg_push,avg_push]
  refine (paired_stage_pin_test R (B.words z) t.val
    (fun a => F (z,B.label z,P.adj,⟨t,a⟩)) (fun x => hF _)).trans ?_
  have ht : (t.val:ℝ) ≤ (T:ℝ) := by exact_mod_cast t.isLt.le
  gcongr

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_pinned_emit_original
#print axioms Response.ERLower.ReportFixed.actual_old_pin_emission
