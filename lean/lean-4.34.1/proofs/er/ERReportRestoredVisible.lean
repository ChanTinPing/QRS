module

public import ERReportRestoredGraph
public import Response.SATGraph.Decode
@[expose] public section

/-! The actual restored visible parent pairing is a lossless recoding
of the old graph and the emitted sibling tuple. No hidden letter is
used to recover the tuple from the restored visible graph. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

section Bayes
variable {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]

theorem weight_injective_recode (q : Probe.Law X) (f : X → Y) (he : Function.Injective f) (x : X) :
    (push q f).w (f x) = q.w x := by
  change (∑ y, q.w y * (atom (f y)).w (f x)) = q.w x
  simp [atom,he.eq_iff]

theorem posterior_injective_recode (q : Probe.Law O) (K : O → Probe.Law X)
    (f : X → Y) (he : Function.Injective f) (x : X) :
    SATGraph.posterior q (fun u => push (K u) f) (f x) = SATGraph.posterior q K x := by
  have h : answer (fun u => push (K u) f) (f x) = answer K x := by
    have eq : (answer (fun u => push (K u) f) (f x)).bit = (answer K x).bit :=
      funext (fun u => weight_injective_recode (K u) f he x)
    cases h₀ : answer (fun u => push (K u) f) (f x)
    cases h₁ : answer K x
    rw [h₀,h₁] at eq
    congr
  unfold SATGraph.posterior
  rw [h]

end Bayes

variable {S A : Type} [Fintype S] [Fintype A] {rev : A → A} {w : S → A}
    (R : Finset S) (r : S) (hr : r ∈ R)

def graphWithNominatedHole (G : Graph (OldSlots R ⊕ SiblingSlots R r)) : Graph S :=
  fun x y => match (splitPhysical R r hr).symm x,(splitPhysical R r hr).symm y with
    | Sum.inl u,Sum.inl v => G u v
    | _,_ => False

omit [Fintype S] [Fintype A] in
theorem graph_with_nominated_hole_injective : Function.Injective (graphWithNominatedHole R r hr) := by
  intro G G' h
  funext u v
  have eq := congrFun (congrFun h (splitPhysical R r hr (Sum.inl u))) (splitPhysical R r hr (Sum.inl v))
  simpa only [graphWithNominatedHole,Equiv.symm_apply_apply] using eq

def encodedActualGraph (x : Graph (OldSlots R) × (SiblingSlots R r → OldSlots R)) : Graph S :=
  graphWithNominatedHole R r hr (Graph.grow x.1 x.2)

omit [Fintype S] [Fintype A] in
theorem encoded_actual_graph_injective : Function.Injective (encodedActualGraph R r hr) := by
  rintro ⟨G,f⟩ ⟨H,g⟩ eq
  have e := graph_with_nominated_hole_injective R r hr eq
  have eG : G = H := congrArg Graph.old e
  subst H
  exact Prod.ext rfl (Graph.grow_injective G e)

omit [Fintype A] in
theorem actual_restored_visible_record (invol : Function.Involutive rev) (k : A → ℕ)
    (P : After rev (keptWord R w) (attachedWord R r w) k) :
    (restoreActualPairing R r hr k P).adj =
      encodedActualGraph R r hr (P.val.cut.adj,(P.val.links P.property.1).old) := by
  unfold encodedActualGraph
  change _ = graphWithNominatedHole R r hr
    (Graph.grow P.val.cut.adj (P.val.links P.property.1).old)
  rw [Pairing.grow_eq P.val.cut invol (P.val.links P.property.1),
    Pairing.attach_cut P.val P.property.1 invol]
  funext x y
  change (appendHoles P.val (nominatedWord r w)).adj ((splitPhysical R r hr).symm x)
    ((splitPhysical R r hr).symm y) = _
  unfold graphWithNominatedHole
  cases (splitPhysical R r hr).symm x <;> cases (splitPhysical R r hr).symm y <;> rfl

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.posterior_injective_recode
#print axioms Response.ERLower.ReportFixed.encoded_actual_graph_injective
#print axioms Response.ERLower.ReportFixed.actual_restored_visible_record
