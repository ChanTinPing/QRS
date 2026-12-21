module

public import ERReportOldStage
@[expose] public section

/-! The short old SingleStage's literal original ordered-injection law
is exactly the guard-conditioned uniform old pool in the cut/rejoin
experiment. This keeps the complete graph and arbitrary hidden reads. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S : Type} [Fintype A] [Fintype Z] [Fintype S]
    {rev : A → A} {n t h H : ℕ} (B : SingleStage rev Z Y S (n+t) h H)
    (R : Finset S) (r : S) (hr : r ∈ R) (e : Fin t ≃ SiblingSlots R r)
    (T : Z → Prop) (a : ℝ) (hH : 0 < H)
    (safe : bad (prefixLaw (after B.q (keep T)) B.requests n)
      (oldBandEvent (rev:=rev) R B.words B.requests a) < 1)
    (fit : ∀ x : Z × (Fin n → A), oldBandEvent (rev:=rev) R B.words B.requests a x →
      ∀ s, orbitDemand rev (requestCensus rev x.2) s ≤ slotCount (keptWord R (B.words x.1)) s)

abbrev ActualShortOldPrefix := (trueShortOldStage B R r hr e T a hH safe fit).Prefix

abbrev ActualOldUniformPool (z : ActualShortOldPrefix B R r hr e T a hH safe fit) :=
  Pool rev (keptWord R (B.words z.val.1)) (preCutStock (keptWord R (B.words z.val.1))
      (requestCensus rev z.val.2))

instance actualOldUniformPool_nonempty (z : ActualShortOldPrefix B R r hr e T a hH safe fit) :
    Nonempty (ActualOldUniformPool B R r hr e T a hH safe fit z) := by
  let S := trueShortOldStage B R r hr e T a hH safe fit
  let x : S.Hidden := ⟨z,S.canonicalPrefix z⟩
  exact ⟨⟨S.state x,old_stage_state_stock B R r hr e T a hH safe fit x⟩⟩

set_option maxHeartbeats 700000 in
theorem old_stage_original_write_actual
    (F : (z : ActualShortOldPrefix B R r hr e T a hH safe fit) →
          Pairing rev (keptWord R (B.words z.val.1)) → ℝ) :
    let S := trueShortOldStage B R r hr e T a hH safe fit
    avg S.original (fun x => F x.1 (S.state x)) =
      avg (select _ _ S.positive) (fun z =>
        avg (Probe.uniform (ActualOldUniformPool B R r hr e T a hH safe fit z)) (fun P => F z P.val)) := by
  let S := trueShortOldStage B R r hr e T a hH safe fit
  change avg S.original (fun x => F x.1 (S.state x)) = _
  rw [S.original_write F]
  apply congrArg (avg (select _ _ S.positive))
  funext z
  let x : S.Hidden := ⟨z,S.canonicalPrefix z⟩
  have same := old_stage_state_stock B R r hr e T a hH safe fit x
  let w := keptWord R (B.words z.val.1)
  have eq (k k' : A → ℕ) (he : k = k') [Nonempty (Pool rev w k)] [Nonempty (Pool rev w k')] :
      avg (Probe.uniform (Pool rev w k)) (fun d => F z d.val) =
        avg (Probe.uniform (Pool rev w k')) (fun d => F z d.val) := by subst k'; rfl
  let _ : Nonempty (Pool rev w (S.state x).stock) := ⟨⟨S.state x,rfl⟩⟩
  let _ : Nonempty (Pool rev w (preCutStock w (requestCensus rev z.val.2))) :=
    actualOldUniformPool_nonempty B R r hr e T a hH safe fit z
  exact eq _ _ (show (S.state x).stock = preCutStock w (requestCensus rev z.val.2) from same)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.old_stage_original_write_actual
