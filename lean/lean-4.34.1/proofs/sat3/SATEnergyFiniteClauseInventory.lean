module

public import SATEnergyCappedRadius
@[expose] public section

/-!
# Finite explicit inventory for a bounded clause window

Given the actual finite incident lists of the graph, the exact
clause ball is enumerated without testing any addresses outside
them. For maximum incident count D its size is at most
D*(1+3D)^radius. This is the bounded physical queue size, not
an independence assertion for its reads.
-/
noncomputable section
open scoped Classical BigOperators
open Set Finset
namespace Response.SATModel.EnergyBridge.RepairClockInput

variable {V C : Type} (W : RepairClockInput V C)

def nextClauses (atV : V → Finset C) (c : C) : Finset C :=
  (Finset.univ : Finset (Fin 3)).biUnion (fun j => atV (W.port c j).1)

def finiteClauseBall (P : RepairClockInput V C) (atV : V → Finset C) (v : V) : ℕ → Finset C
  | 0 => atV v
  | n+1 => let s := finiteClauseBall P atV v n
           s ∪ s.biUnion (P.nextClauses atV)

variable {atV : V → Finset C}
  (hAt : ∀ v c,c∈atV v ↔ W.active c ∧ ∃ j : Fin 3,(W.port c j).1=v)

include hAt in
theorem nextClauses_eq (c d : C) : d∈W.nextClauses atV c ↔ W.Near c d := by
  simp only [nextClauses,Finset.mem_biUnion,Finset.mem_univ,true_and,Near,hAt]
  constructor
  · rintro ⟨j,hD,k,h⟩
    exact ⟨hD,j,k,h.symm⟩
  · rintro ⟨hD,j,k,h⟩
    exact ⟨j,hD,k,h.symm⟩

include hAt in
theorem finiteClauseBall_exact (v : V) (n : ℕ) (c : C) :
    c∈W.finiteClauseBall atV v n ↔ c∈W.clauseBall v n := by
  induction n generalizing c with
  | zero => exact hAt v c
  | succ n ih =>
    unfold finiteClauseBall clauseBall
    simp only [Finset.mem_union,Finset.mem_biUnion,ih,W.nextClauses_eq hAt,Set.mem_union,Set.mem_ofPred_eq]

theorem nextClauses_card (D : ℕ) (hSize : ∀ v,(atV v).card≤D) (c : C) :
    (W.nextClauses atV c).card≤3*D := by
  unfold nextClauses
  refine (Finset.card_biUnion_le).trans ?_
  exact (Finset.sum_le_sum (g:=fun _ => D) (fun j _ => hSize _)).trans_eq (by simp)

theorem finiteClauseBall_card (D : ℕ) (hSize : ∀ v,(atV v).card≤D) (v : V) (n : ℕ) :
    (W.finiteClauseBall atV v n).card≤D*(1+3*D)^n := by
  induction n with
  | zero => simpa only [finiteClauseBall,pow_zero,mul_one] using hSize v
  | succ n ih =>
    let s := W.finiteClauseBall atV v n
    have h : (s.biUnion (W.nextClauses atV)).card ≤ s.card*(3*D) :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g:=fun _ => 3*D)
        (fun c _ => W.nextClauses_card D hSize c)).trans_eq (by simp [mul_comm]))
    change (s ∪ (s.biUnion (W.nextClauses atV))).card≤_
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left h _).trans ?_)
    rw [← mul_one_add, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

end Response.SATModel.EnergyBridge.RepairClockInput

namespace Response.SATModel.EnergyBridge

def treeActiveClauseList (w : RootClockWorld) (v : PhysicalRootVariable) : Finset PhysicalRootClause :=
  ((actualIncidentPorts w.1.1 v).filter (fun e =>
      rootClauseExists w.1.1 e.1 ∧ (namedRootPort e.1 e.2).1=v)).image Prod.fst

theorem treeActiveClauseList_exact (w : RootClockWorld) (v : PhysicalRootVariable) (c : PhysicalRootClause) :
    c∈treeActiveClauseList w v ↔ (actualTreeClockInput w).active c ∧
      ∃ j : Fin 3,((actualTreeClockInput w).port c j).1=v := by
  unfold treeActiveClauseList
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨d,k⟩,he,rfl⟩
    have h := (Finset.mem_filter.mp he).2
    exact ⟨h.1,k,h.2⟩
  · rintro ⟨ha,j,hj⟩
    exact ⟨(c,j),Finset.mem_filter.mpr ⟨actualIncidentPorts_contains _ _ _ ha hj,ha,hj⟩,rfl⟩

theorem treeFiniteClauseBall_exact (w : RootClockWorld) (v : PhysicalRootVariable) (n : ℕ)
    (c : PhysicalRootClause) : c∈(actualTreeClockInput w).finiteClauseBall (treeActiveClauseList w) v n ↔
      c∈(actualTreeClockInput w).clauseBall v n :=
  (actualTreeClockInput w).finiteClauseBall_exact (treeActiveClauseList_exact w) v n c

#print axioms RepairClockInput.finiteClauseBall_card
#print axioms treeFiniteClauseBall_exact
end Response.SATModel.EnergyBridge
