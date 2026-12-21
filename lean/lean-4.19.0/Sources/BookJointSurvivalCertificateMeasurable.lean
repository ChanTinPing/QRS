module

public import BookJointSurvivalCoreSplit
@[expose] public section

/-! Measurable necessary events for static certificate data. The event is
defined by the replays themselves, not a measurable extraction assumption
about the choice of witness in the full chronological trace. -/

namespace JSP960.BookJointSurvival
open JSP960.BookSingleSurvival
open FirstRead MeasureTheory Set
open scoped BigOperators ENNReal

variable {X J K : Type*} [MeasurableSpace X] [Fintype J]
variable {Addr : J → Type*} [∀ j, Fintype (Addr j)]

def certifiedFiber (run : (j : J) → X → List (Addr j) × Bool)
    (kind : (Σ j, Addr j) → K) (x : X) : Prop :=
  (∀ j, (run j x).2 = true) ∧
  (∀ j, ((run j x).1.map (fun a => kind ⟨j,a⟩)).Nodup) ∧
  ∀ j k, j ≠ k →
    ((run j x).1.map (fun a => kind ⟨j,a⟩)).Disjoint
      ((run k x).1.map (fun a => kind ⟨k,a⟩))

theorem measurable_certifiedFiber (run : (j : J) → X → List (Addr j) × Bool)
    (kind : (Σ j, Addr j) → K) (hr : ∀ j, MeasurableFibers (run j)) :
    MeasurableSet {x | certifiedFiber run kind x} := by
  classical
  have hArray : MeasurableFibers (fun x j => run j x) := by
    intro v
    simp only [funext_iff,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hr j (v j)
  exact hArray.event (fun v =>
    (∀ j, (v j).2 = true) ∧
    (∀ j, ((v j).1.map (fun a => kind ⟨j,a⟩)).Nodup) ∧
    ∀ j k, j ≠ k → ((v j).1.map (fun a => kind ⟨j,a⟩)).Disjoint
      ((v k).1.map (fun a => kind ⟨k,a⟩)))

theorem ordered_core_measurable {N : ℕ} (lengths : Fin N → ℕ) :
    MeasurableSet {u : CoreTimeArray lengths | ∀ j, StrictMono (u j)} := by
  simp only [StrictMono,Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun b => MeasurableSet.iInter fun (_ : a < b) => ?_
  exact measurableSet_lt ((measurable_pi_apply a).comp (measurable_pi_apply j))
    ((measurable_pi_apply b).comp (measurable_pi_apply j))

/-- A measurable set is built solely from clock comparisons of scanners
with cutoff coordinates in the selected core or at a deterministic end. -/
theorem replay_certificate_measurable {N : ℕ} (lengths : Fin N → ℕ)
    (kind : (Σ j, Addr j) → K)
    (children : (j : J) → Addr j → List (Addr j))
    (roots : (j : J) → List (Addr j)) (depth : J → ℕ)
    (cut : J → CoreTimeArray lengths → ℝ) (hCut : ∀ j, Measurable (cut j)) :
    MeasurableSet {z : CoreTimeArray lengths × (K → ℝ) |
      (∀ j, StrictMono (z.1 j)) ∧ certifiedFiber
        (fun j (z : CoreTimeArray lengths × (K → ℝ)) => (Eager.scanner (children j) (depth j) (cut j z.1) (roots j)).run
          (fun a => z.2 (kind ⟨j,a⟩))) kind z} := by
  let run (j : J) (z : CoreTimeArray lengths × (K → ℝ)) :=
    (Eager.scanner (children j) (depth j) (cut j z.1) (roots j)).run (fun a => z.2 (kind ⟨j,a⟩))
  change MeasurableSet ((Prod.fst ⁻¹' {u : CoreTimeArray lengths | ∀ j, StrictMono (u j)}) ∩
    {z | certifiedFiber run kind z})
  refine (ordered_core_measurable lengths |>.preimage measurable_fst).inter ?_
  exact measurable_certifiedFiber run kind fun j =>
    scanner_measurable (fun (z : CoreTimeArray lengths × (K → ℝ)) a => z.2 (kind ⟨j,a⟩)) (fun a => (measurable_pi_apply (kind ⟨j,a⟩)).comp measurable_snd)
      (children j) (depth j) (fun (z : CoreTimeArray lengths × (K → ℝ)) => cut j z.1) ((hCut j).comp measurable_fst) (roots j)

end JSP960.BookJointSurvival
