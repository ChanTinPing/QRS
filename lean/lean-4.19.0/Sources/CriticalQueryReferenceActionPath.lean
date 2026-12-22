module

public import CriticalQueryReferenceActionHistory
public import CriticalQueryReferenceActionDecode
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

/-- If a visible decoder supplies the population and bin sizes, the
physical reference marked action kernel is the common observable
kernel, not merely a family of hidden conditional laws. -/
theorem referenceAction_visible_event_conditional
    (R : Finset V) (g : RefFIFOState V→Prop) (W i : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (K : List (VisibleFIFOReport J W)→FiniteLaw (VisibleFIFOReport J W))
    (hK : ∀ x,referenceActionFineKernel R g W q hp.le hq.le bin (referenceActionState R g x i)=
      K (referenceGraphHistory (referenceActionOut R g W bin) i x))
    (h : List (VisibleFIFOReport J W)) (E : VisibleFIFOReport J W→Prop) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let out := referenceActionOut R g W bin
    eventProb p (fun x => referenceGraphHistory out i x=h∧E (out i x)) =
      eventProb p (fun x => referenceGraphHistory out i x=h)*eventProb (K h) E := by
  classical
  dsimp only
  let T := referenceActionAugmentedTape R g i
  let out := referenceActionOut R g W bin
  let p := bitField (E:=Finset V) q hp.le hq.le
  let H := referenceGraphHistory out i
  let vis (z : (ℕ×List (Finset V×Bool))×(Finset V→Option Bool)) : List (VisibleFIFOReport J W) :=
    if hZ : ∃ x,T x=z then H (Classical.choose hZ) else []
  have hId (x : Finset V→Bool) : vis (T x)=H x := by
    have hEx : ∃ y,T y=T x := ⟨x,rfl⟩
    simp only [vis,dite_eq_left hEx]
    exact referenceActionReportHistory_observed R g W i bin x (Classical.choose hEx) (Classical.choose_spec hEx)
  have hFine (z : (ℕ×List (Finset V×Bool))×(Finset V→Option Bool)) (E : VisibleFIFOReport J W→Prop) :
      eventProb p (fun x => T x=z∧E (out i x))=
        eventProb p (fun x => T x=z)*eventProb (K (vis z)) E := by
    by_cases hz : ∃ x,T x=z
    · obtain ⟨x,hx⟩ := hz
      subst z
      rw [hId,←hK]
      exact reference_action_output_given_augmented_tape R g W i q hp hq bin x E
    · have hL : (fun x : Finset V→Bool => T x=z∧E (out i x))=(fun _ => False) := by
        funext x
        simp [show T x≠z from fun he => hz ⟨x,he⟩]
      have hR : (fun x : Finset V→Bool => T x=z)=(fun _ => False) := by
        funext x
        simp [show T x≠z from fun he => hz ⟨x,he⟩]
      rw [hL,hR]
      simp [eventProb]
  have hx := reference_visible_coarsen_exact p T vis (out i) K hFine h E
  simpa only [hId] using hx

theorem referenceAction_visible_path_law
    (R : Finset V) (g : RefFIFOState V→Prop) (W : ℕ)
    (q : ℝ) (hp : 0<q) (hq : q<1)
    (bin : ∀ s : RefFIFOState V,↥(s.queue.tail.toFinset)→J)
    (K : List (VisibleFIFOReport J W)→FiniteLaw (VisibleFIFOReport J W))
    (hK : ∀ i x,referenceActionFineKernel R g W q hp.le hq.le bin (referenceActionState R g x i)=
      K (referenceGraphHistory (referenceActionOut R g W bin) i x))
    (n : ℕ) :
    mapLaw (bitField (E:=Finset V) q hp.le hq.le)
      (referenceGraphReportPath (referenceActionOut R g W bin) n 0)=pathLaw K [] n := by
  apply reference_graph_visible_path_law _ _ _
  intro i h a
  have H := referenceAction_visible_event_conditional R g W i q hp hq bin K (hK i) h (·=a)
  rwa [reference_event_atom] at H

end
end JSP960.CriticalQuery.Reference
