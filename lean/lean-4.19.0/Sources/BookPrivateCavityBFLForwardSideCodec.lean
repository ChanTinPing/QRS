module

public import BookPrivateCavityBFLForwardPhysicalGate
public import BookPrivateCavityBFLForwardPinUpper
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookJointSurvival

noncomputable local instance (g : Graph) (os : Finset Offer)
    (hw : ∀ t ∈ os, Eligible g t) (u : GraphVertex g) :
    DecidableRel (linkRelation g os hw u) := fun _ _ => Classical.propDecidable _

theorem forwardSideFan_predecessor_succ {k : ℕ} (F : ForwardSideFan k) (j : Fin k) :
    F.predecessor j.succ = F.label j.castSucc := by
  have h : j.succ ≠ (0:Fin (k+1)) := by simp
  rw [ForwardSideFan.predecessor,ite_eq_right h]
  congr 1

theorem true_side_path_of_live_test_map {k : ℕ} (F : ForwardSideFan k)
    (g : Graph) (os : Finset Offer) (hw : ∀ t ∈ os, Eligible g t)
    (hpool : ∀ t,Eligible g t → t∈os)
    (hsort : ∀ e∈g.toFinset,e.1<e.2)
    (u : GraphVertex g) (f : ℕ→ℕ) (hU : f F.hub=u.val)
    (hInj : Set.InjOn f (F.vertices Finset.univ))
    (hLive : ∀ e∈F.edges,canonicalEdge (f e.1) (f e.2) ∈ g) :
    ∃ w : Fin (k+1) → CutEdge g,
      (∀ i, (w i).val = edge u.val (f (F.label i))) ∧
      (∀ i, offEndpoint u.val (w i).val = f (F.label i)) ∧
      Function.Injective w ∧
      w 0 ∈ physicalBFLGate g u (f F.left) ∧
      w (Fin.last k) ∈ physicalBFLGate g u (f F.right) ∧
      ∀ j : Fin k, linkRelation g os hw u (w j.castSucc) (w j.succ) := by
  classical
  obtain ⟨hSp,hP,hR⟩ := (F.host_tests_iff_link_path g f).mp hLive
  have hMem i : F.label i ∈ F.vertices Finset.univ :=
    F.label_mem_vertices.mpr (Finset.mem_univ _)
  have hH : F.hub ∈ F.vertices Finset.univ := by simp [ForwardSideFan.vertices]
  have hDiff (i : Fin (k+1)) : u.val ≠ f (F.label i) := by
    intro he
    have hh := hInj hH (hMem i) (hU.trans he)
    exact F.free_ne_hub i hh.symm
  let w (i : Fin (k+1)) : CutEdge g :=
    ⟨edge u.val (f (F.label i)),List.mem_toFinset.mpr (hU ▸ hSp i)⟩
  have hOff (i : Fin (k+1)) : offEndpoint u.val (w i).val = f (F.label i) :=
    offEndpoint_of_spoke _ _ (hDiff i)
  have hG (i : Fin (k+1)) (z : ℕ) (hG : edge (f (F.label i)) z ∈ g) :
      w i ∈ physicalBFLGate g u z := by
    simp only [physicalBFLGate,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨spoke_endpoint _ _,by rw [hOff]; exact hG⟩
  have hW : Function.Injective w := by
    intro i j hij
    have h := congrArg (fun e : CutEdge g => offEndpoint u.val e.val) hij
    change offEndpoint u.val (w i).val = offEndpoint u.val (w j).val at h
    rw [hOff,hOff] at h
    exact F.label.injective (hInj (hMem i) (hMem j) h)
  refine ⟨w,fun _ => rfl,hOff,hW,?_,hG _ _ hR,?_⟩
  · apply hG
    have h := hP 0
    change edge (f (F.predecessor 0)) (f (F.label 0)) ∈ g at h
    rw [ForwardSideFan.predecessor,ite_eq_left rfl,edge_comm] at h
    exact h
  · intro j
    apply (actual_link_spokes g os hw hpool hsort u _ _).mpr
    refine ⟨spoke_endpoint _ _,spoke_endpoint _ _,?_,?_⟩
    · rw [hOff,hOff]
      intro he
      have hf := F.label.injective (hInj (hMem _) (hMem _) he)
      have hh := congrArg Fin.val hf
      change j.val=j.val+1 at hh
      omega
    · rw [hOff,hOff]
      have hh := hP j.succ
      rw [forwardSideFan_predecessor_succ] at hh
      exact List.mem_toFinset.mpr hh

end JSP960.BookPrivateCavity

