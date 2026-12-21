module

public import ERReportMarked
public import ERReportJointSplice
@[expose] public section

/-! From an actual globally conditioned stage to one marked-root cut on
each original prefix. The fresh typed word does not become independent
during this step: its original root rate is the explicit multiplier. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {Z Y A S C O : Type} [Fintype Z] [Fintype A] [Fintype S] [Fintype O]
    {rev : A → A} {m h H : ℕ}
    (B : SingleStage rev Z Y S m h H) (R : Finset S) (r : S)

def stageRootEvent (x : B.Hidden) : Prop := visibleRoot R r (B.state x)

def stageRootRate (z : B.Prefix) : ℝ :=
  avg (Probe.uniform (B.Injection z)) (fun x =>
    if visibleRoot R r (sewBlank B.hr x) then (1:ℝ) else 0)

theorem stageRootRate_mem (z : B.Prefix) : stageRootRate B R r z ∈ Set.Icc (0:ℝ) 1 := by
  change prob (Probe.uniform (B.Injection z))
    (keep (fun x => visibleRoot R r (sewBlank B.hr x))) ∈ _
  exact Pins.mem _ _

theorem actual_stage_root_mass :
    prob B.original (keep (stageRootEvent B R r)) =
      avg (select _ _ B.positive) (stageRootRate B R r) := by
  unfold prob SingleStage.original
  rw [avg_stacked]
  rfl

variable (hr : r ∈ R) (census : B.Prefix → Counts C) (k : Z → Counts C → A → ℕ)
  (emit : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
  (fallback : Z → Counts C → Probe.Law O)

def stageCut (z : B.Prefix) : Probe.Law O :=
  cutLaw (v := nominatedWord r (B.words z.val.1)) B.hr (k z.val.1)
    (fun c P => emit z.val.1 (restoreActualPairing R r hr (k z.val.1 c) P))
    (fallback z.val.1) (census z)

/-- The literal original stage conditioned on the visible physical root
has this exact restored joint hidden/public law. Each cut reads the
original physical addresses and full original tape. The denominator is
the actual total root rate, not a surrogate independent word weight. -/
theorem actual_rooted_stage_avg
    (stateStock : ∀ z : B.Prefix, (sewBlank B.hr (B.canonicalPrefix z)).stock =
      pinnedStock (k z.val.1 (census z)) (nominatedWord r (B.words z.val.1)))
    (compatible : ∀ z : B.Prefix, Nonempty (Pool rev (keptWord R (B.words z.val.1)) (fun a =>
      demand rev (attachedWord R r (B.words z.val.1)) a + k z.val.1 (census z) a)))
    (rootPos : 0 < avg (select _ _ B.positive) (stageRootRate B R r)) (F : O → ℝ) :
    avg (after B.original (keep (stageRootEvent B R r)))
      (fun x => avg (emit (B.raw x) (B.state x)) F) =
    avg (select _ _ B.positive) (fun z =>
      stageRootRate B R r z * avg (stageCut B R r hr census k emit fallback z) F) /
    avg (select _ _ B.positive) (stageRootRate B R r) := by
  apply (eq_div_iff rootPos.ne').2
  rw [mul_comm,← actual_stage_root_mass B R r,bayes,SingleStage.original,avg_stacked]
  apply congrArg (avg (select _ _ B.positive))
  funext z
  change avg (Probe.uniform (B.Injection z))
    (fun d => (keep (fun x => visibleRoot R r (sewBlank B.hr x))).bit d *
      avg (emit z.val.1 (sewBlank B.hr d)) F) = _
  rw [show (fun d : B.Injection z =>
        (keep (fun x => visibleRoot R r (sewBlank B.hr x))).bit d *
          avg (emit z.val.1 (sewBlank B.hr d)) F) =
      (fun d => if visibleRoot R r (sewBlank B.hr d) then avg (emit z.val.1 (sewBlank B.hr d)) F
        else 0) by
      funext d
      by_cases h : visibleRoot R r (sewBlank B.hr d) <;> simp [keep,h]]
  exact actual_marked_read R r hr B.hr (B.canonicalPrefix z) (k z.val.1) (census z)
    (stateStock z) (compatible z) (emit z.val.1) (fallback z.val.1) F

/-- Quantified L¹ splice from actual globally rooted physics to holding
the same cut per guard-supported original prefix. The rare event costs
only its *relative* deviation here. -/
theorem actual_rooted_stage_L1
    (stateStock : ∀ z : B.Prefix, (sewBlank B.hr (B.canonicalPrefix z)).stock =
      pinnedStock (k z.val.1 (census z)) (nominatedWord r (B.words z.val.1)))
    (compatible : ∀ z : B.Prefix, Nonempty (Pool rev (keptWord R (B.words z.val.1)) (fun a =>
      demand rev (attachedWord R r (B.words z.val.1)) a + k z.val.1 (census z) a)))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hrel : ∀ z : B.Prefix, |stageRootRate B R r z - c| ≤ c*ε) :
    posteriorL1 (SATGraph.mix (after B.original (keep (stageRootEvent B R r)))
      (fun x => emit (B.raw x) (B.state x)))
      (SATGraph.mix (select _ _ B.positive) (stageCut B R r hr census k emit fallback)) ≤ 4*ε := by
  let q := select _ _ B.positive
  let u := stageRootRate B R r
  have hb : avg q (fun z => |u z-c|) ≤ c*ε :=
    (Probe.mono q hrel).trans_eq (avg_const q _)
  have lo : c/2 ≤ avg q u := by
    have hd := abs_avg_sub q u (fun _ => c)
    rw [avg_const] at hd
    have hr := (abs_le.mp (hd.trans hb)).1
    have hce := mul_le_mul_of_nonneg_left hsmall hc.le
    linarith
  have pos : 0 < avg q u := (half_pos hc).trans_le lo
  apply l1_of_bounded_tests
  intro F hF
  rw [SATGraph.avg_mix,SATGraph.avg_mix,
    actual_rooted_stage_avg B R r hr census k emit fallback stateStock compatible pos F]
  let f := fun z => avg (stageCut B R r hr census k emit fallback z) F
  have fBound (z : B.Prefix) : |f z| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ hF).trans_eq (avg_const _ _))
  have t := normalizedTilt_bound q u f c 1 pos fBound
  simp only [mul_one] at t
  calc
    _ ≤ 2 * avg q (fun z => |u z - c|) / avg q u := t
    _ ≤ (2*(c*ε))/(c/2) := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num)) pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hc) lo)
    _ = _ := by field_simp [hc.ne']; ring

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_rooted_stage_avg
#print axioms Response.ERLower.ReportFixed.actual_rooted_stage_L1
