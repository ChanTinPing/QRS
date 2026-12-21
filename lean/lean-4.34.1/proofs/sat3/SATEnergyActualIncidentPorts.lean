module

public import SATEnergyActualClockRepair
public import SATEnergyActualUpwardCut
@[expose] public section

/-!
# The physical clock reads a finite incident list at each variable

A route predecessor with a nonzero history is a genuine clause port.
The list enumerates its enclosing clause and its two finite signed
child lists, so no default phantom address is part of a real readout.
Later finite-radius approximation can use this instead of asserting
continuity for quantification over artificial infinitely many ports.
-/
noncomputable section
open scoped Classical
open Finset
namespace Response.SATModel.EnergyBridge

def actualIncidentPorts (p : BareTriple) (v : PhysicalRootVariable) : Finset ActualRootPort :=
  (Finset.univ.image (fun j : Fin 3 => (namedParentClause v,j))) ∪
    (Finset.univ.biUnion (fun s : Bool =>
      (Finset.range (rootChildCount p v s)).image (fun k => (some (v,s,k),0))))

theorem actualIncidentPorts_contains (p : BareTriple) (v : PhysicalRootVariable) (e : ActualRootPort)
    (he : rootClauseExists p e.1) (hv : (namedRootPort e.1 e.2).1 = v) :
    e ∈ actualIncidentPorts p v := by
  rcases parent_or_owner e with h|⟨u,s,k,hu,hi,hj⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨e.2,Finset.mem_univ _,Prod.ext ((congrArg namedParentClause hv).symm.trans h.symm) rfl⟩)
  · have hj₀ : e.2 = 0 := Fin.ext hj
    have hEq : u = v := by
      rw [hu,hj₀] at hv
      exact hv
    have hN : k < rootChildCount p u s := by
      rw [hu] at he
      exact he.2
    subst u
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨s,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hN,Prod.ext hu.symm hj₀.symm⟩⟩)

theorem trueRound_is_physical (w : RootClockWorld) (past : ActualHistory) (t : ℕ) (e : ActualRootPort)
    (h : trueRound w past t e) : rootClauseExists w.1.1 e.1 := by
  obtain ⟨k,hk,_⟩ := (actualRound_update w past t e).mp h
  exact hk.1

theorem actualClockHistory_is_physical (w : RootClockWorld) (L : ℕ) (e : ActualRootPort) (r : ℕ)
    (h : actualClockHistory w L e r) : rootClauseExists w.1.1 e.1 := by
  induction L with
  | zero => exact h.elim
  | succ L ih =>
    by_cases hL : r=L
    · subst r
      rw [actualClockHistory_writes] at h
      exact trueRound_is_physical _ _ _ _ h
    · rw [actualClockHistory_preserves _ _ _ hL] at h
      exact ih h

theorem projectedCavityReq (w : RootClockWorld) (past : ActualHistory)
    (hp : ∀ e t,past e t → rootClauseExists w.1.1 e.1) (dst : ActualRootPort) (t : ℕ) (b : Bool) :
    trueCavityReq w past dst.1 dst.2 t b ↔
      trueProposal w (namedRootPort dst.1 dst.2).1 t (frameBit (namedRootPort dst.1 dst.2).2 b) ∨
      ∃ src ∈ actualIncidentPorts w.1.1 (namedRootPort dst.1 dst.2).1, makesValue src dst b ∧ past src t := by
  constructor
  · rintro (h|⟨e,hm,ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,actualIncidentPorts_contains _ _ _ (hp e t ht) hm.2.1,hm,ht⟩
  · rintro (h|⟨e,_,hm,ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,hm,ht⟩

theorem projectedVariableReq (w : RootClockWorld) (past : ActualHistory)
    (hp : ∀ e t,past e t → rootClauseExists w.1.1 e.1) (v : PhysicalRootVariable) (t : ℕ) (b : Bool) :
    fullTrueVariableReq w past v t b ↔ trueProposal w v t b ∨
      ∃ e ∈ actualIncidentPorts w.1.1 v,(namedRootPort e.1 e.2).1 = v ∧
        (namedRootPort e.1 e.2).2 = b ∧ past e t := by
  constructor
  · rintro (h|⟨e,hV,hB,ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,actualIncidentPorts_contains _ _ _ (hp e t ht) hV,hV,hB,ht⟩
  · rintro (h|⟨e,_,hV,hB,ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,hV,hB,ht⟩

#print axioms actualIncidentPorts_contains
#print axioms actualClockHistory_is_physical
#print axioms projectedCavityReq
#print axioms projectedVariableReq
end Response.SATModel.EnergyBridge
