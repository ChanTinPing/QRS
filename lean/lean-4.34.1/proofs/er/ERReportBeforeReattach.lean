module

public import ERReportStageSplice
@[expose] public section

/-! The pre/post paid experiment really uses the same old matching.
Once the original shorter prefix has room for every fresh word, the
old matching law forgets the fresh word exactly, via cancellation of
the fresh demands against the corrected stock. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing Response.Observation
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A S J U : Type} [Fintype A] [Fintype S] [Fintype J] [Fintype U]
  {rev : A → A} {n : ℕ} (w : S → A) (hrev : Function.Involutive rev)

def preCutStock (c : Counts (RequestOrbit rev)) (a : A) : ℕ :=
  slotCount w a - orbitDemand rev c a

def localCorrectedStock (u : J → A) (c : Counts (RequestOrbit rev)) (a : A) : ℕ :=
  slotCount w a - (orbitDemand rev c a + demand rev u a)

theorem exact_pre_stock (u : J → A) (c : Counts (RequestOrbit rev))
    (room : ∀ a, orbitDemand rev c a + demand rev u a ≤ slotCount w a) :
    (fun a => demand rev u a + localCorrectedStock w u c a) = preCutStock w c := by
  funext a
  unfold localCorrectedStock preCutStock
  have h := room a
  omega

include hrev in
theorem realized_pre_pool
    (requests : Fin n → A) (fit : ∀ a, orbitDemand rev (requestCensus rev requests) a ≤ slotCount w a) :
    Nonempty (Pool rev w (preCutStock w (requestCensus rev requests))) := by
  have Q : Nonempty (BlankOrder rev w requests) := by
    apply (has_attachment _ _).mpr
    intro a
    rw [all_slots_blank,← orbitDemand_actual_list rev hrev requests]
    exact fit a
  let P := Classical.choice Q
  refine ⟨⟨sewBlank hrev P,?_⟩⟩
  funext a
  have z := (Pairing.blank rev w).sew_stock P hrev a
  change demand rev (asks rev requests) a + (sewBlank hrev P).stock a = _ at z
  rw [all_slots_blank,← orbitDemand_actual_list rev hrev requests] at z
  change orbitDemand rev (requestCensus rev requests) a + (sewBlank hrev P).stock a = _ at z
  unfold preCutStock
  omega

def beforeReattached (u : J → A) (c : Counts (RequestOrbit rev)) (fallback : Probe.Law (Pairing rev w)) :
    Probe.Law (Pairing rev w) :=
  reattachedLaw (w := w) (u := u) hrev (localCorrectedStock w u) (fun _ P => atom P.val.cut) (fun _ => fallback) c

set_option maxHeartbeats 700000 in
/-- Actual before-marginal of the compatible reattachment. Under a
physical-room certificate it is independent of the fresh word, not
just equal in observable stock. -/
theorem before_reattached_original_old (u : J → A) (c : Counts (RequestOrbit rev))
    [Nonempty (Pool rev w (preCutStock w c))]
    (room : ∀ s, orbitDemand rev c s + demand rev u s ≤ slotCount w s)
    (fallback : Probe.Law (Pairing rev w)) :
    beforeReattached w hrev u c fallback =
      push (Probe.uniform (Pool rev w (preCutStock w c))) Subtype.val := by
  have he := exact_pre_stock w u c room
  have ne : Nonempty (Pool rev w (fun a => demand rev u a + localCorrectedStock w u c a)) := by
    rw [he]
    infer_instance
  apply law_ext
  intro F
  rw [beforeReattached,reattachedLaw,dite_eq_left ne]
  simp only [SATGraph.avg_mix,avg_push,avg_atom]
  have seq (Q : Pool rev w (fun a => demand rev u a + localCorrectedStock w u c a)) :
      avg (Probe.uniform (Attachment Q.val u)) (fun a =>
          F ((poolEquiv hrev w u (localCorrectedStock w u c) ⟨Q,a⟩).val.cut)) = F Q.val := by
    have eq (a : Attachment Q.val u) :
        ((poolEquiv hrev w u (localCorrectedStock w u c) ⟨Q,a⟩).val.cut) = Q.val := by
      exact congrArg (fun z : Σ P : Pool rev w (fun a => demand rev u a + localCorrectedStock w u c a),
        Attachment P.val u => z.1.val)
        ((poolEquiv hrev w u (localCorrectedStock w u c)).symm_apply_apply ⟨Q,a⟩)
    simp only [eq,avg_const]
  rw [show (fun Q : Pool rev w (fun a => demand rev u a + localCorrectedStock w u c a) =>
      avg (Probe.uniform (Attachment Q.val u)) (fun a =>
        F ((poolEquiv hrev w u (localCorrectedStock w u c) ⟨Q,a⟩).val.cut))) =
      (fun Q => F Q.val) from funext seq]
  have same (j j' : A → ℕ) (e : j = j') [Nonempty (Pool rev w j)] [Nonempty (Pool rev w j')] :
      avg (Probe.uniform (Pool rev w j)) (fun P => F P.val) =
        avg (Probe.uniform (Pool rev w j')) (fun P => F P.val) := by subst j'; rfl
  exact same _ _ he

theorem fresh_independent_before (freshPrior : Probe.Law U) (fresh : U → J → A) (c : Counts (RequestOrbit rev))
    [Nonempty (Pool rev w (preCutStock w c))]
    (room : ∀ u s, orbitDemand rev c s + demand rev (fresh u) s ≤ slotCount w s)
    (fallback : U → Probe.Law (Pairing rev w)) :
    SATGraph.joint freshPrior (fun u => beforeReattached w hrev (fresh u) c (fallback u)) =
      SATGraph.joint freshPrior (fun _ => push (Probe.uniform (Pool rev w (preCutStock w c))) Subtype.val) := by
  congr 1
  funext u
  exact before_reattached_original_old w hrev (fresh u) c (room u) (fallback u)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.before_reattached_original_old
#print axioms Response.ERLower.ReportFixed.fresh_independent_before
