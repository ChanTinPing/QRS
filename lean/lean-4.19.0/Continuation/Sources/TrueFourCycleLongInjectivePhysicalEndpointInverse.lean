module

public import TrueFourCycleLongInjectivePhysicalEndpoint
public import TrueFourCycleLongInjectiveEndpointPositive
public import TrueFourCycleEffectivePhysicalLinkRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_list_closed_split_reverse (G : Graph) (m : ℕ) (x z : ℕ) (f : Fin m→ℕ)
    (hE : ∀ i : Fin (m+1), edge (Fin.cons (α:=fun _=>ℕ) x f i) (Fin.snoc (α:=fun _=>ℕ) f z i)∈G) :
    longInjectiveLinkWalk G x (List.ofFn (Fin.snoc (α:=fun _=>ℕ) f z)) := by
  induction m generalizing x with
  | zero =>
    have HH : List.ofFn (Fin.snoc (α:=fun _=>ℕ) f z)=[z] := by rw [List.ofFn_succ]; simp; exact Fin.snoc_last (α:=fun _ : Fin (0+1)=>ℕ) z f
    rw [HH]
    exact ⟨hE 0,trivial⟩
  | succ m hm =>
    let q := Fin.tail f
    have hF : Fin.snoc (α:=fun _=>ℕ) f z = Fin.cons (α:=fun _=>ℕ) (f 0) (Fin.snoc (α:=fun _=>ℕ) q z) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    rw [hF,List.ofFn_cons]
    refine ⟨?_,hm (f 0) q ?_⟩
    · simpa only [hF,Fin.cons_zero] using hE 0
    · intro i
      simpa only [hF,q,Fin.cons_succ,Fin.cons_self_tail] using hE i.succ

theorem longInjective_physical_endpoint_positive_to_walk
    (G : Graph) (u : GraphVertex G) (hS : ∀ e∈G.toFinset,e.1<e.2)
    (D : ℝ) (hD : 0<D) (m : ℕ) (x z : LongInjectiveNeighbour G u)
    (f : Fin m→LongInjectiveNeighbour G u)
    (hPos : 0<longInjectiveEndpointWord (effectivePhysicalLink G u D) m
      (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z)
      (fun i=>longInjective_neighbour_spoke G u hS (f i))) :
    longInjectiveLinkWalk G x.val (List.ofFn (Fin.snoc (α:=fun _=>ℕ) (fun i=>(f i).val) z.val)) := by
  let E := longInjective_neighbour_spoke G u hS
  have H := (longInjective_endpoint_word_pos_iff (effectivePhysicalLink G u D)
    (effective_physical_link_nonneg G u hD.le) m (E x) (E z) (fun i=>E (f i))).mp hPos
  apply longInjective_list_closed_split_reverse
  intro i
  have H' := H i
  have A : Fin.cons (α:=fun _=>effectivePhysicalSpoke G u) (E x) (fun j=>E (f j)) i = E (Fin.cons (α:=fun _=>LongInjectiveNeighbour G u) x f i) := by
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  have B : Fin.snoc (α:=fun _=>effectivePhysicalSpoke G u) (fun j=>E (f j)) (E z) i = E (Fin.snoc (α:=fun _=>LongInjectiveNeighbour G u) f z i) := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  have A' : (Fin.cons (α:=fun _=>LongInjectiveNeighbour G u) x f i).val=Fin.cons (α:=fun _=>ℕ) x.val (fun j=>(f j).val) i := by
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  have B' : (Fin.snoc (α:=fun _=>LongInjectiveNeighbour G u) f z i).val=Fin.snoc (α:=fun _=>ℕ) (fun j=>(f j).val) z.val i := by
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  rw [A,B] at H'
  let a := Fin.cons (α:=fun _=>LongInjectiveNeighbour G u) x f i
  let b := Fin.snoc (α:=fun _=>LongInjectiveNeighbour G u) f z i
  have hEdges : edge a.val b.val∈G := by
    by_contra hNo
    have hK : effectivePhysicalLink G u D (E a) (E b)=0 := by
      change (if offEndpoint u.val (edge u.val a.val)≠offEndpoint u.val (edge u.val b.val) ∧
        edge (offEndpoint u.val (edge u.val a.val))
          (offEndpoint u.val (edge u.val b.val))∈G.toFinset then D⁻¹ else 0)=0
      simp [offEndpoint_of_spoke _ _ a.property.1.symm,
        offEndpoint_of_spoke _ _ b.property.1.symm,hNo]
    rw [hK] at H'
    exact (lt_irrefl 0) H'
  rwa [←A',←B']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
