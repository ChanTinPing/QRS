module

public import ERReportGuardedReattach
public import ERReportOldStageWrite
@[expose] public section

/-! Exactly the corrected reattached kernel at each *actual old*
guarded row. The fresh law is still the external original draw;
this per-prefix identity only checks the physical pool and restore. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S O : Type} [Fintype A] [Fintype Z] [Fintype S] [Fintype O]
    {rev : A → A} {n t h H : ℕ} (B : SingleStage rev Z Y S (n+t) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (T : Z → Prop) (a : ℝ) (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)
    (fit : ∀ x : Z × (Fin n → A), oldBandEvent (rev:=rev) R B.words B.requests a x →
      ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (B.words x.1)) s)
    (emit : (z : Z) → Pairing rev (B.words z) → Probe.Law O)
    (fallback : Z → Counts (RequestOrbit rev) → Probe.Law O)

set_option maxHeartbeats 1200000 in
theorem guarded_short_prefix_rejoins (z : ActualShortOldPrefix B R r hr e T a hH safe fit)
    (room : ∀ a, orbitDemand rev (requestCensus rev z.val.2) a +
       demand rev (attachedWord R r (B.words z.val.1)) a ≤ slotCount (keptWord R (B.words z.val.1)) a)
    (F : O → ℝ) :
    let w := keptWord R (B.words z.val.1)
    let u := attachedWord R r (B.words z.val.1)
    let c := requestCensus rev z.val.2
    let stk := actualStageStock B R r z.val.1 c
    let pre : Probe.Law (ActualOldUniformPool B R r hr e T a hH safe fit z) := Probe.uniform _
    let eq : (fun s => demand rev u s + stk s) = preCutStock w c := exact_pre_stock w u c room
    avg (trueShortReattachKernel B R r hr emit fallback z.val) F =
    avg pre (fun Q =>
      let P : Pool rev w (fun s => demand rev u s + stk s) := ⟨Q.val, Q.property.trans eq.symm⟩
      haveI := (P.val.has_attachment u).mpr (fun s => by rw [P.property]; exact Nat.le_add_right _ _)
      avg (Probe.uniform (Attachment P.val u)) (fun att =>
        avg (emit z.val.1 (restoreActualPairing R r hr stk (poolEquiv B.hr w u stk ⟨P,att⟩))) F)) := by
  let w := keptWord R (B.words z.val.1)
  let u := attachedWord R r (B.words z.val.1)
  let c := requestCensus rev z.val.2
  let stk := actualStageStock B R r z.val.1 c
  let k' := fun a => demand rev u a + stk a
  have eq : k' = preCutStock w c := exact_pre_stock w u c room
  let S₀ := ActualOldUniformPool B R r hr e T a hH safe fit z
  let _ : Nonempty (Pool rev w k') := by
    rw [eq]
    exact actualOldUniformPool_nonempty B R r hr e T a hH safe fit z
  change avg (trueShortReattachKernel B R r hr emit fallback z.val) F = _
  unfold trueShortReattachKernel reattachedLaw
  rw [dite_eq_left (inferInstance : Nonempty (Pool rev w k'))]
  simp only [SATGraph.avg_mix]
  let e₀ : S₀ ≃ Pool rev w k' := {
    toFun := fun Q => ⟨Q.val,Q.property.trans eq.symm⟩
    invFun := fun P => ⟨P.val,P.property.trans eq⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  unfold avg
  rw [← e₀.sum_comp]
  have hc : Fintype.card (Pool rev (keptWord R (B.words z.val.1))
      (fun s => demand rev (attachedWord R r (B.words z.val.1)) s +
        actualStageStock B R r z.val.1 (requestCensus rev z.val.2) s)) =
      Fintype.card (ActualOldUniformPool B R r hr e T a hH safe fit z) :=
    (Fintype.card_congr e₀).symm
  simp only [Probe.uniform,hc]
  rfl

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.guarded_short_prefix_rejoins
