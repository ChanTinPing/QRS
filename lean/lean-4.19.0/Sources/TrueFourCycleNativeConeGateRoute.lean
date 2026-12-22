module

public import TrueFourCycleNativeConeDirectedGate
public import Mathlib.Data.List.Chain
@[expose] public section

/-! A real chain of internal invocations in a planted open cone is a
consecutive ordinal interval in each orientation. In particular no
named core face is charged twice, even though its physical type can
be in the candidate roster of both endpoint callers. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open scoped List
noncomputable section

variable {L : ℕ} {O C : Type*} {g : Graph} {os : List Offer}

def actualConeGateRoute (P : Presentation O C g os) (τ : Fin L→Offer) :
    C→List (Fin L×O)→Prop
  | _,[] => True
  | c,(j,o)::ls => o∈P.catalog c ∧ P.kind o=τ j ∧ actualConeGateRoute P τ (P.next o) ls

theorem actual_cone_gate_route_forward
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (c : C) (k : Fin L) (ls : List (Fin L×O))
    (hPar : (P.data c).parent=some (τ k)) (hF : (P.data c).focus⊆{coneSpoke v vs k.succ,coneRim vs k})
    (hRoute : actualConeGateRoute P τ c ls) :
    (k::ls.map Prod.fst).IsChain (fun i j=>j.val=i.val+1) := by
  induction ls generalizing c k with
  | nil => simp
  | cons x ls ih =>
    obtain ⟨j,o⟩ := x
    obtain ⟨ho,hKind,hTail⟩ := hRoute
    obtain ⟨hNext,hPorts⟩ := native_cone_next_gate_forward P v vs hv τ hτ ho k j hPar hKind hF
    have hp : (P.data (P.next o)).parent=some (τ j) := (P.childParent c o ho).trans (congrArg some hKind)
    exact List.isChain_cons_cons.mpr ⟨hNext,ih (P.next o) j hp (by rw [hPorts]) hTail⟩

theorem actual_cone_gate_route_backward
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    (c : C) (k : Fin L) (ls : List (Fin L×O))
    (hPar : (P.data c).parent=some (τ k))
    (hF : (P.data c).focus⊆{coneSpoke v vs k.castSucc,coneRim vs k})
    (hRoute : actualConeGateRoute P τ c ls) :
    (k::ls.map Prod.fst).IsChain (fun i j=>i.val=j.val+1) := by
  induction ls generalizing c k with
  | nil => simp
  | cons x ls ih =>
    obtain ⟨j,o⟩ := x
    obtain ⟨ho,hKind,hTail⟩ := hRoute
    obtain ⟨hNext,hPorts⟩ := native_cone_next_gate_backward P v vs hv τ hτ ho k j hPar hKind hF
    have hp : (P.data (P.next o)).parent=some (τ j) := (P.childParent c o ho).trans (congrArg some hKind)
    exact List.isChain_cons_cons.mpr ⟨hNext,ih (P.next o) j hp (by rw [hPorts]) hTail⟩

theorem ascending_cone_route_index (k : Fin L) (ls : List (Fin L))
    (h : (k::ls).IsChain (fun i j=>j.val=i.val+1)) :
    ∀ i (hi : i<ls.length), ls[i].val=k.val+i+1 := by
  induction ls generalizing k with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h
    intro i hi
    cases i with
    | zero => exact h1
    | succ i =>
      have hq := ih q h2 i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
      simp only [List.getElem_cons_succ]
      omega

theorem descending_cone_route_index (k : Fin L) (ls : List (Fin L))
    (h : (k::ls).IsChain (fun i j=>i.val=j.val+1)) :
    ∀ i (hi : i<ls.length), ls[i].val+i+1=k.val := by
  induction ls generalizing k with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h
    intro i hi
    cases i with
    | zero => exact h1.symm
    | succ i =>
      have hq := ih q h2 i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
      simp only [List.getElem_cons_succ]
      omega

end
end JSP960.TrueFourCycle

