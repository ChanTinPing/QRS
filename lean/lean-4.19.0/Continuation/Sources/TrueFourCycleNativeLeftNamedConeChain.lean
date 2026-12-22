module

public import TrueFourCycleNativeConeNamedRoster
public import TrueFourCycleNativeRoutedConePort
@[expose] public section

/-! An actual named left-cone scan follows a single, deterministic
ladder of real calls. It cannot jump back along the omitted parent or
pick a different candidate in the named bank. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

def leftNamedConeCall (c : Call Root g os B) (τ : Fin L→OfferType os) : ℕ→Call Root g os B
  | 0 => c
  | i+1 => if h : i<L then nextCall (leftNamedConeCall c τ i,τ ⟨i,h⟩) else leftNamedConeCall c τ i

@[simp] theorem left_named_cone_call_succ (c : Call Root g os B) (τ : Fin L→OfferType os)
    (i : Fin L) :
    leftNamedConeCall c τ (i.val+1)=nextCall (leftNamedConeCall c τ i.val,τ i) := by
  rw [leftNamedConeCall,dite_eq_left i.isLt]

set_option maxHeartbeats 8000000 in
theorem left_named_cone_call_port_and_admission
    (hinit : ∀ U∈os,Eligible g U) (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r) :
    let P := actualPresentation Root g os B hinit
    let c := leftNamedConeCall r τ
    (∀ i : Fin (L+1), RoutedConePort P true v xs (fun j=>(τ j).val) (c i.val) i ∧ supportedFocus (c i.val)) ∧
    (∀ i : Fin L,(c i.val,τ i)∈catalog (c i.val)) := by
  classical
  intro P c
  have hAdmit (i : Fin L)
      (hI : RoutedConePort P true v xs (fun j=>(τ j).val) (c i.val) i.castSucc) :
      (c i.val,τ i)∈catalog (c i.val) := by
    by_cases hi : i.val=0
    · have he : i.val=0 := hi
      have hc : c i.val=r := by change leftNamedConeCall r τ i.val=r; rw [he]; rfl
      rw [hc]
      apply catalog_mem.mpr
      refine ⟨rfl,?_⟩
      unfold candidate
      change some (τ i).val≠(physicalCall r).parent ∧
        ∃ e∈(physicalCall r).focus,e∈(τ i).val.edges
      rw [show (physicalCall r).parent=none by simp [physicalCall,hP],hF]
      refine ⟨by simp,coneSpoke v xs 0,by simp,mem_faceEdges.mp ?_⟩
      exact (coneSpoke_incident_gate_iff v xs hV (τ i).val 0 i (hτ i)).mpr
        (.inl (Fin.ext hi.symm))
    · let j : Fin L := ⟨i.val-1,by have := i.isLt; omega⟩
      have hv : j.val+1=i.val := by dsimp [j]; omega
      have hC : c i.val=nextCall (c j.val,τ j) := by
        rw [←hv]
        exact left_named_cone_call_succ r τ j
      have hJ : j.succ=i.castSucc := Fin.ext hv
      have hFocus := routed_cone_port_focus_eq_frontier P true v xs (fun j=>(τ j).val) hI
      have hQ : (physicalCall (c i.val)).focus={coneSpoke v xs j.succ,coneRim xs j} := by
        change (physicalCall (c i.val)).focus=directionalFrontier true v xs i.castSucc at hFocus
        rw [hFocus,←hJ]
        simp only [directionalFrontier,ite_true,coneForwardReach,Fin.val_succ]
        have hI : (Finset.univ.filter (fun t : Fin L=>t.val+1=j.val+1))={j} := by
          ext z
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,Nat.add_right_cancel_iff]
          exact Fin.ext_iff.symm
        rw [hI,Finset.image_singleton]
        ext w
        simp
      have hPar : (physicalCall (c i.val)).parent=some (τ j).val := by rw [hC]; rfl
      exact (actual_named_forward_catalog_iff hinit v xs hV τ hτ _ j i hPar hQ).mpr hv.symm
  have hFull (i : ℕ) : ∀ hi : i<L+1,
      RoutedConePort P true v xs (fun j=>(τ j).val) (c i) ⟨i,hi⟩ ∧ supportedFocus (c i) := by
    induction i with
    | zero =>
      intro _
      exact ⟨.endpoint _ hF,hSup⟩
    | succ i ih =>
      intro hi
      let j : Fin L := ⟨i,by omega⟩
      have hj := ih (by omega)
      have hAd := hAdmit j hj.1
      have hn := (routed_port_next_named_progress P true v xs hV (fun z=>(τ z).val) hτ
        hj.1 hAd j rfl).2
      change RoutedConePort P true v xs (fun j=>(τ j).val) (c (i+1)) j.succ ∧ supportedFocus (c (i+1))
      have hStep : c (i+1)=nextCall (c i,τ j) := left_named_cone_call_succ r τ j
      rw [hStep]
      exact ⟨hn,eager_child_supported _ _⟩
  exact ⟨fun i=>hFull i.val i.isLt,fun i=>hAdmit i (hFull i.val (by have := i.isLt; omega)).1⟩

theorem left_named_cone_all_actual_named_entries
    (hinit : ∀ U∈os,Eligible g U) (v : ℕ) (xs : Fin (L+1)↪ℕ) (hV : ∀ i,v≠xs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,xs j.castSucc,xs j.succ})
    (r : Call Root g os B) (hF : (physicalCall r).focus={coneSpoke v xs 0})
    (hP : r.parent=none) (hSup : supportedFocus r)
    (i : Fin (L+1)) (j : Fin L) :
    (leftNamedConeCall r τ i.val,τ j)∈catalog (leftNamedConeCall r τ i.val) ↔ i=j.castSucc := by
  let P := actualPresentation Root g os B hinit
  obtain ⟨hPort,hAdm⟩ := left_named_cone_call_port_and_admission hinit v xs hV τ hτ r hF hP hSup
  constructor
  · intro h
    exact (routed_port_next_named_progress P true v xs hV (fun z=>(τ z).val) hτ (hPort i).1 h j rfl).1
  · intro hi
    subst i
    exact hAdm j

end
end JSP960.TrueFourCycle
