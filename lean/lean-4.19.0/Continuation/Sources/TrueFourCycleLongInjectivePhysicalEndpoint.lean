module

public import TrueFourCycleLongInjectiveEndpointProjection
public import TrueFourCycleLongInjectiveSpokeCoords
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.OfFn
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem longInjective_link_chain (G : Graph) (x : ℕ) (W : List ℕ) :
    longInjectiveLinkWalk G x W ↔ List.IsChain (fun a b=>edge a b∈G) (x :: W) := by
  induction W generalizing x with
  | nil => simp [longInjectiveLinkWalk]
  | cons y W ih => simp only [longInjectiveLinkWalk, List.isChain_cons_cons, ih]

theorem longInjective_list_closed_split_edge (G : Graph) (m : ℕ) (x z : ℕ) (f : Fin m→ℕ)
    (hW : longInjectiveLinkWalk G x (List.ofFn (Fin.snoc (α:=fun _=>ℕ) f z))) :
    ∀ i : Fin (m+1), edge (Fin.cons (α:=fun _=>ℕ) x f i) (Fin.snoc (α:=fun _=>ℕ) f z i)∈G := by
  induction m generalizing x with
  | zero =>
    intro i
    have hi : i=0 := by omega
    subst i
    change edge x z∈G
    have hL : List.ofFn (Fin.snoc (α:=fun _=>ℕ) f z) = [z] := by
      rw [List.ofFn_succ]
      simp
      exact Fin.snoc_last (α:=fun _ : Fin (0+1)=>ℕ) z f
    rw [hL] at hW
    exact hW.1
  | succ m hm =>
    let q := Fin.tail f
    have hF : Fin.snoc (α:=fun _=>ℕ) f z = Fin.cons (α:=fun _=>ℕ) (f 0) (Fin.snoc (α:=fun _=>ℕ) q z) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    rw [hF,List.ofFn_cons] at hW
    obtain ⟨hHead,hTail⟩ := hW
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [hF,Fin.cons_zero] using hHead
    · simpa only [Fin.cons_succ,hF,q,Fin.cons_self_tail] using hm (f 0) q hTail j

theorem longInjective_physical_endpoint_word_mass
    (G : Graph) (u : GraphVertex G) (hS : ∀ e∈G.toFinset,e.1<e.2)
    (D : ℝ) (m : ℕ) (x z : LongInjectiveNeighbour G u)
    (f : Fin m→LongInjectiveNeighbour G u)
    (hW : longInjectiveLinkWalk G x.val (List.ofFn (Fin.snoc (α:=fun _=>ℕ) (fun i=>(f i).val) z.val))) :
    longInjectiveEndpointWord (effectivePhysicalLink G u D) m
      (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z)
      (fun i=>longInjective_neighbour_spoke G u hS (f i)) = (D⁻¹)^(m+1) := by
  let E := longInjective_neighbour_spoke G u hS
  apply longInjective_endpoint_positive_constant
  intro i
  have A : Fin.cons (α:=fun _=>effectivePhysicalSpoke G u) (E x) (fun j=>E (f j)) i = E (Fin.cons (α:=fun _=>LongInjectiveNeighbour G u) x f i) := by
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  have B : Fin.snoc (α:=fun _=>effectivePhysicalSpoke G u) (fun j=>E (f j)) (E z) i = E (Fin.snoc (α:=fun _=>LongInjectiveNeighbour G u) f z i) := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  rw [A,B]
  apply longInjective_neighbour_link_letter
  have H := longInjective_list_closed_split_edge G m x.val z.val (fun j=>(f j).val) hW i
  have A' : (Fin.cons (α:=fun _=>LongInjectiveNeighbour G u) x f i).val=Fin.cons (α:=fun _=>ℕ) x.val (fun j=>(f j).val) i := by
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  have B' : (Fin.snoc (α:=fun _=>LongInjectiveNeighbour G u) f z i).val=Fin.snoc (α:=fun _=>ℕ) (fun j=>(f j).val) z.val i := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  simpa only [A',B'] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
