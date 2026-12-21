module

public import ERReportRootPhysical
public import ERReportCutJoint
@[expose] public section

/-! The actual physical rooted conditional parent and the cut-law kernel
used by the averaged orbit-offset comparison emit exactly the same
hidden/public record. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Pairing
open Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A C O : Type} [Fintype S] [Fintype A] [Fintype C] [Fintype O]
  {rev : A → A} {w : S → A} (R : Finset S) (r : S) (hr : r ∈ R)
  (hrev : Function.Involutive rev)

abbrev keptWord (R : Finset S) (w : S → A) : OldSlots R → A := fun s => w s.val
abbrev attachedWord (R : Finset S) (r : S) (w : S → A) : SiblingSlots R r → A := fun s => w s.val
abbrev nominatedWord (r : S) (w : S → A) : Unit → A := fun _ => w r

private theorem uniform_avg_same {T : Type} [Nonempty T] (p q : Fintype T)
    (f : T → ℝ) :
    @avg T p (@Probe.uniform T p inferInstance) f =
      @avg T q (@Probe.uniform T q inferInstance) f := by
  cases Subsingleton.elim p q
  rfl

set_option maxHeartbeats 500000 in
omit [Fintype C] in
theorem actual_rooted_emits_cutLaw
    (stk : Counts C → A → ℕ) (c : Counts C)
    (emit : (c : Counts C) → After rev (keptWord R w) (attachedWord R r w) (stk c) → Probe.Law O)
    (fallback : Counts C → Probe.Law O)
    (hh : Nonempty (Pool rev (keptWord R w)
      (fun a => demand rev (attachedWord R r w) a + stk c a)))
    [Nonempty (StagedExternal (rev := rev) (w := w) R r (stk c))] :
    SATGraph.mix (Probe.uniform (StagedExternal (rev := rev) (w := w) R r (stk c))) (fun Q =>
      emit c (removePinnedExternal (stk c) (stagedExternalEquiv (rev := rev) (w := w) R r hr (stk c) Q)))
      = cutLaw (v := nominatedWord r w) hrev stk emit fallback c := by
  apply law_ext
  intro F
  unfold cutLaw
  rw [dite_eq_left hh,SATGraph.avg_mix,SATGraph.avg_mix]
  let f (Q : PhysicalExternal (rev := rev) (w := w) R r (stk c)) : ℝ :=
    avg (emit c (removePinnedExternal (stk c) Q)) F
  have hE := staged_uniform_rooted (rev := rev) (w := w) R r hr (stk c) f
  refine (uniform_avg_same _ _ _).trans (hE.trans ?_)
  have nBase := hh
  have nExternal : Nonempty (PhysicalExternal (rev := rev) (w := w) R r (stk c)) :=
    nonemptyPinnedExternal hrev (stk c)
  exact uniform_avg_same _ _ _

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_rooted_emits_cutLaw
