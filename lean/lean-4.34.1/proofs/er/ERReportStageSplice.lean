module

public import ERReportStageStocks
@[expose] public section

/-! Whole D2 finite bound using the actual original stage: global root,
guard from the original tape, and iid offset of the shorter orbit census.
All three steps emit the same physical hidden/public record. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

theorem emission_drop_guard {X O : Type} [Fintype X] [Fintype O]
    (q : Probe.Law X) (E : X → Prop) (K : X → Probe.Law O) :
    posteriorL1 (SATGraph.mix (after q (keep E)) K) (SATGraph.mix q K) ≤ 2 * bad q E := by
  apply l1_of_bounded_tests
  intro F hF
  rw [SATGraph.avg_mix,SATGraph.avg_mix]
  let f := fun x => avg (K x) F
  let u := prob q (keep E)
  let q₁ := after q (keep E)
  let q₂ := after q (flip (keep E))
  have hb (P : Probe.Law X) : |avg P f| ≤ 1 :=
    (abs_avg _ _).trans ((Probe.mono _ (fun x =>
      (abs_avg _ _).trans ((Probe.mono _ hF).trans_eq (avg_const _ _)))).trans_eq (avg_const _ _))
  have decomp : avg q f = u*avg q₁ f+(1-u)*avg q₂ f := by
    unfold u q₁ q₂
    rw [← Response.ER.Pins.opposite,bayes,bayes,← Probe.add]
    apply congrArg (avg q)
    funext x
    unfold Pins.flip
    ring
  change |avg q₁ f - avg q f| ≤ 2*(1-u)
  rw [decomp,show avg q₁ f - (u*avg q₁ f+(1-u)*avg q₂ f) =
    (1-u)*(avg q₁ f-avg q₂ f) by ring]
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Pins.mem _ _).2), mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hb q₁,hb q₂]))
    (sub_nonneg.mpr (Pins.mem _ _).2)

private theorem actual_cut_fixed_length {A S J I O : Type} [Fintype A] [Fintype S]
    [Fintype J] [Fintype I] [Fintype O] {rev : A → A} {w : S → A} {u : J → A} {v : I → A}
    (hrev : Function.Involutive rev) (stk : Counts (RequestOrbit rev) → A → ℕ)
    (emit : (c : Counts (RequestOrbit rev)) → After rev w u (stk c) → Probe.Law O)
    (fallback : Counts (RequestOrbit rev) → Probe.Law O)
    (p : Probe.Law A) (n t : ℕ) (off : List (RequestOrbit rev)) (len : off.length = t)
    {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a) :
    posteriorL1
      (SATGraph.mix (iid p (Fin (n+t))) (fun r =>
        cutLaw (v := v) hrev stk emit fallback (requestCensus rev r - vector off)))
      (SATGraph.mix (iid p (Fin n)) (fun r =>
        reattachedLaw hrev stk emit fallback (requestCensus rev r))) ≤
      (t:ℝ) / Real.sqrt (((n:ℝ)+1)*p₀) := by
  subst t
  exact actual_cut_joint_orbit (v := v) hrev stk emit fallback p n off hp hp₀

variable {Z Y A S O : Type} [Fintype Z] [Fintype A] [Fintype S] [Fintype O]
    {rev : A → A} {n h H t : ℕ}
    (B : SingleStage rev Z Y S (n+t) h H) (R : Finset S) (r : S) (hr : r ∈ R)
    (e : Fin t ≃ SiblingSlots R r)
    (emit : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)

def restoredStage (x : Z × (Fin (n+t) → A)) : Probe.Law O :=
  cutLaw (v := nominatedWord r (B.words x.1)) B.hr (actualStageStock B R r x.1)
    (fun c P => emit x.1 (restoreActualPairing R r hr (actualStageStock B R r x.1 c) P))
    (fallback x.1) (requestCensus rev x.2 - vector (actualStageOffset B R r e x.1))

def reattachedStage : Probe.Law O :=
  SATGraph.mix B.q (fun z => SATGraph.mix (iid B.requests (Fin n)) (fun requests =>
    reattachedLaw B.hr (actualStageStock B R r z)
      (fun c P => emit z (restoreActualPairing R r hr (actualStageStock B R r z c) P))
      (fallback z) (requestCensus rev requests)))

theorem restoredStage_offset {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ B.requests.w a) :
    posteriorL1 (SATGraph.mix (prefixLaw B.q B.requests (n+t))
      (restoredStage B R r hr e emit fallback))
      (reattachedStage B R r hr emit fallback) ≤
      (t:ℝ) / Real.sqrt (((n:ℝ)+1)*p₀) := by
  rw [show SATGraph.mix (prefixLaw B.q B.requests (n+t)) (restoredStage B R r hr e emit fallback) =
      SATGraph.mix B.q (fun z => SATGraph.mix (iid B.requests (Fin (n+t))) (fun requests =>
        restoredStage B R r hr e emit fallback (z,requests))) by
    apply law_ext
    intro f
    rw [SATGraph.avg_mix,SATGraph.avg_mix,prefixLaw,SATGraph.avg_mix]
    apply congrArg (avg B.q)
    funext z
    rw [SATGraph.avg_mix,avg_push]]
  refine (lawL1_same_prefix B.q _ _).trans ?_
  refine (Probe.mono B.q (g := fun _ => (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀)) ?_).trans_eq (avg_const _ _)
  intro z
  exact actual_cut_fixed_length (v := nominatedWord r (B.words z)) B.hr
    (actualStageStock B R r z)
    (fun c P => emit z (restoreActualPairing R r hr (actualStageStock B R r z c) P))
    (fallback z) B.requests n t (actualStageOffset B R r e z) (actualStageOffset_length B R r e z)
    hp hp₀

include e in
set_option maxHeartbeats 700000 in
/-- True finite joint D2 at a fixed nominated star/port. The old
requests have length n, the exact original guarded stage has n+t,
and the local physical root removes its t actual outward requests.
The fallback is evaluated only on infeasible corrected rows generated
by the unguarded comparison, not substituted for any original good row. -/
theorem actual_stage_orbit_splice
    (buffer : 1 ≤ h)
    (floor : ∀ (z : B.Prefix) a, 2*t ≤ orbitDemand rev (requestCensus rev z.val.2) a)
    {c ε p₀ : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hrel : ∀ z : B.Prefix, |stageRootRate B R r z-c| ≤ c*ε)
    (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ B.requests.w a) :
    posteriorL1 (SATGraph.mix (after B.original (keep (stageRootEvent B R r)))
      (fun x => emit (B.raw x) (B.state x))) (reattachedStage B R r hr emit fallback) ≤
      4*ε + 2*bad (prefixLaw B.q B.requests (n+t)) B.event +
        (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) := by
  let U := SATGraph.mix (after B.original (keep (stageRootEvent B R r)))
    (fun x => emit (B.raw x) (B.state x))
  let q := prefixLaw B.q B.requests (n+t)
  let K := restoredStage B R r hr e emit fallback
  let Z := SATGraph.mix (select q B.event B.positive)
    (stageCut B R r hr (actualStageCount B R r e) (actualStageStock B R r) emit fallback)
  let Y := SATGraph.mix q K
  let V := reattachedStage B R r hr emit fallback
  have a : posteriorL1 U Z ≤ 4*ε :=
    actual_rooted_stage_L1 B R r hr (actualStageCount B R r e) (actualStageStock B R r) emit fallback
      (fun z => (actual_stage_stock_and_pool B R r hr e buffer z (floor z)).1)
      (fun z => (actual_stage_stock_and_pool B R r hr e buffer z (floor z)).2)
      hc hε hsmall hrel
  have eZ : Z = SATGraph.mix (after q (keep B.event)) K := by
    apply law_ext
    intro f
    rw [SATGraph.avg_mix,SATGraph.avg_mix]
    exact avg_select B.positive (fun x => avg (K x) f)
  have b : posteriorL1 Z Y ≤ 2*bad q B.event := by
    rw [eZ]
    exact emission_drop_guard q B.event K
  have d : posteriorL1 Y V ≤ (t:ℝ)/Real.sqrt (((n:ℝ)+1)*p₀) :=
    restoredStage_offset B R r hr e emit fallback hp hp₀
  have left := (lawL1_triangle U Z Y).trans (add_le_add a b)
  exact (lawL1_triangle U Y V).trans (add_le_add left d)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.restoredStage_offset
#print axioms Response.ERLower.ReportFixed.actual_stage_orbit_splice
