module

public import ERReportRootEmit
public import ERReportBufferOrbit
@[expose] public section

/-! Exact finite, globally rooted read of the literal original tape and
pairing. First guard the original prefix; do not draw a fresh word or
condition its prior independently of the actual named-root rate. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

private theorem marked_uniform_avg {X : Type} [Fintype X] [Nonempty X]
    (E : X → Prop) [Nonempty {x // E x}] (f : X → ℝ) :
    avg (Probe.uniform X) (fun x => if E x then f x else 0) =
      prob (Probe.uniform X) (keep E) *
        avg (Probe.uniform {x // E x}) (fun x => f x.val) := by
  rw [show (fun x => if E x then f x else 0) =
      (fun x => (keep E).bit x * f x) by funext x; by_cases h : E x <;> simp [keep,h]]
  rw [mass_keep,prob_keep]
  simp only [Probe.uniform,avg, sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hp : 0 < (Fintype.card {x // E x}:ℝ) := by positivity
  field_simp [hp.ne']

variable {Z Y A S C O : Type} [Fintype Z] [Fintype A] [Fintype S] [Fintype O]
  {rev : A → A} {m h H : ℕ}

/-- Visible event on the physical parent: the chosen slot is a hole
and each of its original siblings has an old mate. -/
def visibleRoot (R : Finset S) (r : S) {w : S → A} (P : Pairing rev w) : Prop :=
  P.Hole r ∧ ∀ j ∈ R, j ≠ r → ∃ u ∉ R, P.adj j u

/-- Return to the exact original named pairing, not to its degree sequence
nor to a reordered graph. -/
def restoreActualPairing (R : Finset S) (r : S) (hr : r ∈ R)
    {w : S → A} (k : A → ℕ) (a : After rev (keptWord R w) (attachedWord R r w) k) :
    Pairing rev w :=
  ((stagedExternalEquiv R r hr k).symm ((removePinnedExternal k).symm a)).val.val

private theorem transfer_uniform {T : Type} [Nonempty T] (i j : Fintype T)
    (f : T → ℝ) :
    @avg T i (@Probe.uniform T i inferInstance) f =
      @avg T j (@Probe.uniform T j inferInstance) f := by
  cases Subsingleton.elim i j
  rfl

set_option maxHeartbeats 500000 in
/-- At fixed input and original ordered requests, the real guarded graph
with the marked event is exactly a marked cut. The factor is the true
joint named-hole-and-outward probability on this same prefix. -/
theorem actual_marked_read (R : Finset S) (r : S) (hr : r ∈ R)
    (invol : Function.Involutive rev)
    {w : S → A} {a : Fin m → A} [Nonempty (Response.ERLower.BlankOrder rev w a)]
    (d₀ : Response.ERLower.BlankOrder rev w a)
    (k : Counts C → A → ℕ) (c : Counts C)
    (stateStock : (Response.ERLower.sewBlank invol d₀).stock =
        pinnedStock (k c) (nominatedWord r w))
    (compatible : Nonempty (Pool rev (keptWord R w) (fun a =>
      demand rev (attachedWord R r w) a + k c a)))
    (emit : Pairing rev w → Probe.Law O) (fallback : Counts C → Probe.Law O)
    (F : O → ℝ) :
    let state := Response.ERLower.sewBlank invol (w := w)
    avg (Probe.uniform (Response.ERLower.BlankOrder rev w a)) (fun d =>
      if visibleRoot R r (state d) then avg (emit (state d)) F else 0) =
      (avg (Probe.uniform (Response.ERLower.BlankOrder rev w a)) (fun d =>
        if visibleRoot R r (state d) then (1:ℝ) else 0)) *
      avg (cutLaw (v := nominatedWord r w) invol k
        (fun c P => emit (restoreActualPairing R r hr (k c) P)) fallback c) F := by
  let X := Pool rev w (pinnedStock (k c) (nominatedWord r w))
  let E : X → Prop := fun P => visibleRoot R r P.val
  let _ : Nonempty (Pool rev (keptWord R w)
      (fun a => demand rev (attachedWord R r w) a + k c a)) := compatible
  have hStage : Nonempty (StagedExternal (rev := rev) (w := w) R r (k c)) :=
    ⟨(stagedExternalEquiv R r hr (k c)).symm
      (Classical.choice (nonemptyPinnedExternal invol (k c)))⟩
  let _ : Nonempty (StagedExternal (rev := rev) (w := w) R r (k c)) := hStage
  let _ : Nonempty {P : X // E P} := hStage
  let _ : Nonempty X := ⟨(Classical.choice hStage).val⟩
  let f : Pairing rev w → ℝ := fun P => avg (emit P) F
  have write (g : Pairing rev w → ℝ) :
      avg (Probe.uniform (Response.ERLower.BlankOrder rev w a))
        (fun d => g (Response.ERLower.sewBlank invol d)) =
      avg (Probe.uniform X) (fun P => g P.val) := by
    have high := Response.ERLower.uniform_sewBlank invol d₀
      (fun P => g (P.val))
    have stockEq (j j' : A → ℕ) (e : j = j') [Nonempty (Pool rev w j)]
        [Nonempty (Pool rev w j')] :
        avg (Probe.uniform (Pool rev w j)) (fun P => g P.val) =
          avg (Probe.uniform (Pool rev w j')) (fun P => g P.val) := by
      subst j'
      rfl
    exact high.trans (stockEq _ _ stateStock)
  have combined :
      avg (Probe.uniform {P : X // E P}) (fun P => f P.val.val) =
      avg (cutLaw (v := nominatedWord r w) invol k
        (fun c P => emit (restoreActualPairing R r hr (k c) P)) fallback c) F := by
    rw [← actual_rooted_emits_cutLaw (rev := rev) (w := w) R r hr invol k c
      (fun c P => emit (restoreActualPairing R r hr (k c) P)) fallback compatible,
      SATGraph.avg_mix]
    have he : (fun P : {P : X // E P} => f P.val.val) = (fun P =>
        avg (emit (restoreActualPairing R r hr (k c)
          (removePinnedExternal (k c) (stagedExternalEquiv R r hr (k c) P)))) F) := by
      funext P
      simp only [f,restoreActualPairing,Equiv.symm_apply_apply]
      let E₁ := stagedExternalEquiv (rev := rev) (w := w) R r hr (k c)
      have ee := E₁.symm_apply_apply (show StagedExternal (rev := rev) (w := w) R r (k c) from P)
      change avg (emit P.val.val) F = avg (emit (E₁.symm (E₁ P)).val.val) F
      rw [ee]
    rw [he]
    exact transfer_uniform _ _ _
  change avg (Probe.uniform (Response.ERLower.BlankOrder rev w a))
      (fun d => if visibleRoot R r (Response.ERLower.sewBlank invol d) then
        f (Response.ERLower.sewBlank invol d) else 0) = _
  rw [write (fun P => if visibleRoot R r P then f P else 0)]
  rw [show (avg (Probe.uniform (Response.ERLower.BlankOrder rev w a)) (fun d =>
      if visibleRoot R r (Response.ERLower.sewBlank invol d) then (1:ℝ) else 0)) =
    prob (Probe.uniform X) (keep E) by
      rw [write (fun P => if visibleRoot R r P then (1:ℝ) else 0)]
      rfl]
  exact (marked_uniform_avg E (fun P => f P.val)).trans (by rw [combined])

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_marked_read
