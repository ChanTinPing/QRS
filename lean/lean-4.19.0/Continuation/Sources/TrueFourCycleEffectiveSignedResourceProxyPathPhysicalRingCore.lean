module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeWheelInverse
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open Finset
open scoped Classical
noncomputable section

/-- Any literal physical loop-free wheel contains all the resources of
its recovered open cone plus closure. The only remaining induced
condition is absence of *extra* edges. -/
theorem effective_proxy_physical_ring_has_cone_resources
    {k : ℕ} {g : Graph} {D : ℝ} (y : effectivePhysicalClosedPath g k D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) :
    ∃ xs : Fin (k+3)↪ℕ,
      (∀ j,offEndpoint y.1.val (y.2.1 j).1.1=xs j) ∧
      (∀ j,y.1.val≠xs j) ∧
      conePathCore y.1.val xs⊆g.toFinset := by
  classical
  let u := y.1
  let z := y.2.1
  let e : effectivePhysicalSpoke g u ↪ ℕ :=
    ⟨fun f=>offEndpoint u.val f.1.1,effective_physical_offendpoint_injective g u hSort⟩
  let w := z.trans e
  have hSpoke (j : Fin (k+3)) : edge u.val (w j)=(z j).1.1 :=
    (star_edge_offEndpoint u.val (z j).1.1 (hSort _ (z j).1.2) (z j).2).1
  have hNe (j : Fin (k+3)) : u.val≠w j :=
    (star_edge_offEndpoint u.val (z j).1.1 (hSort _ (z j).1.2) (z j).2).2.symm
  have hRim (j : Fin (k+3)) : edge (w j) (w (rimNext j))∈g.toFinset := by
    have H := y.2.2 j
    by_contra h
    apply H
    change (if w j≠w (rimNext j) ∧
      edge (w j) (w (rimNext j))∈g.toFinset then D⁻¹ else 0)=0
    exact ite_eq_right (fun H=>h H.2)
  have hArc (i : Fin (k+2)) : rimNext i.castSucc=i.succ := by
    unfold rimNext
    have hilt : i.castSucc.val + 1 < k+3 := by
      change i.val + 1 < k+3
      have H := i.isLt
      omega
    rw [dite_eq_left hilt]
    rfl
  have hEnd : rimNext (Fin.last (k+2))=(0:Fin (k+3)) := by
    unfold rimNext
    rw [dite_eq_right (by simp)]
    rfl
  refine ⟨w,(fun _=>rfl),hNe,?_⟩
  intro f hf
  rcases mem_insert.mp hf with h|h
  · rw [h]
    unfold conePathClosure
    have H := hRim (Fin.last (k+2))
    rw [hEnd,edge_comm] at H
    exact H
  · rcases mem_union.mp h with hw|hw
    · rcases mem_image.mp hw with ⟨j,_,rfl⟩
      rw [hSpoke]
      exact (z j).1.2
    · rcases mem_image.mp hw with ⟨j,_,rfl⟩
      have H := hRim j.castSucc
      rw [hArc] at H
      exact H

#print axioms effective_proxy_physical_ring_has_cone_resources
end
end JSP960.TrueFourCycle
