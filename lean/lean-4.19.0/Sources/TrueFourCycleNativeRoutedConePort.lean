module

public import TrueFourCycleNativeConeFirstName
@[expose] public section

/-! Physical named-route state indexed by its current link
spoke. The dynamic entry port of any following ordinary branch
is one of exactly the frontal spoke and (past the endpoint)
the preceding rim. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open Set
noncomputable section
variable {L : ℕ} {O C : Type*} {g : Graph} {os : List Offer}

def directionalFrontier {L : ℕ} (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ) (p : Fin (L+1)) : Finset Edge :=
  if dir then coneForwardReach v vs p else coneBackwardReach v vs p

inductive RoutedConePort (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (τ : Fin L→Offer) : C→Fin (L+1)→Prop
  | endpoint (c : C) (hFocus : (P.data c).focus={coneSpoke v vs (if dir then 0 else Fin.last L)}) :
      RoutedConePort P dir v vs τ c (if dir then 0 else Fin.last L)
  | moved (c : C) (j : Fin L) (hParent : (P.data c).parent=some (τ j))
      (hFocus : (P.data c).focus={coneSpoke v vs (if dir then j.succ else j.castSucc),coneRim vs j}) :
      RoutedConePort P dir v vs τ c (if dir then j.succ else j.castSucc)

theorem routed_cone_port_focus_eq_frontier
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (τ : Fin L→Offer) {c : C} {p : Fin (L+1)} (h : RoutedConePort P dir v vs τ c p) :
    (P.data c).focus=directionalFrontier dir v vs p := by
  classical
  cases h with
  | endpoint hFocus =>
    rw [hFocus]
    cases dir
    · simp only [directionalFrontier,Bool.false_eq_true,ite_false,coneBackwardReach]
      have ht : (Finset.univ.filter (fun j : Fin L=>j.val=(Fin.last L).val))=∅ := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_last,Finset.notMem_empty]
        exact iff_false_intro (fun h=>by omega)
      rw [ht,Finset.image_empty,Finset.union_empty]
    · simp [directionalFrontier,coneForwardReach]
  | moved j hParent hFocus =>
    rw [hFocus]
    cases dir
    · simp only [directionalFrontier,Bool.false_eq_true,ite_false,coneBackwardReach,Fin.val_castSucc]
      have ht : (Finset.univ.filter (fun i : Fin L=>i.val=j.val))={j} := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact Fin.ext_iff.symm
      rw [ht,Finset.image_singleton]
      ext f
      simp
    · simp only [directionalFrontier,ite_true,coneForwardReach,Fin.val_succ]
      have ht : (Finset.univ.filter (fun i : Fin L=>i.val+1=j.val+1))={j} := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.add_right_cancel_iff]
        exact Fin.ext_iff.symm
      rw [ht,Finset.image_singleton]
      ext f
      simp

set_option maxHeartbeats 2100000 in
theorem routed_port_next_named_progress
    (P : Presentation O C g os) (dir : Bool) (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (hv : ∀ i,v≠vs i) (τ : Fin L→Offer)
    (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {p : Fin (L+1)} (hc : RoutedConePort P dir v vs τ c p)
    {o : O} (ho : o∈P.catalog c) (j : Fin L) (hj : P.kind o=τ j) :
    p=(if dir then j.castSucc else j.succ) ∧
    RoutedConePort P dir v vs τ (P.next o) (if dir then j.succ else j.castSucc) := by
  have hPar := (P.childParent c o ho).trans (congrArg some hj)
  cases hc with
  | endpoint hFocus =>
    have hs := native_cone_first_named_step P dir v vs hv τ hτ ho j hj hFocus
    refine ⟨?_,.moved _ j hPar hs.2⟩
    apply Fin.ext
    cases dir <;> simpa using hs.1.symm
  | moved i hp hf =>
    cases dir
    · have hf' : (P.data c).focus⊆{coneSpoke v vs i.castSucc,coneRim vs i} := hf ▸ Finset.Subset.rfl
      obtain ⟨hi,hF⟩ := native_cone_next_gate_backward P v vs hv τ hτ ho i j hp hj hf'
      exact ⟨Fin.ext hi,.moved _ j hPar hF⟩
    · have hf' : (P.data c).focus⊆{coneSpoke v vs i.succ,coneRim vs i} := hf ▸ Finset.Subset.rfl
      obtain ⟨hi,hF⟩ := native_cone_next_gate_forward P v vs hv τ hτ ho i j hp hj hf'
      exact ⟨Fin.ext hi.symm,.moved _ j hPar hF⟩

end
end JSP960.TrueFourCycle

