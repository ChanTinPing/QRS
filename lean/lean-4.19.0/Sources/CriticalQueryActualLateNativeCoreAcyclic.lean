module

public import CriticalQueryActualLateNativeCyclicKeyFibre
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_acyclic_has_no_chordless_support (G : SimpleGraph V) (C : Finset V)
    (hG : G.IsAcyclic) : ¬forestChordlessCycleSupport G C := by
  rintro ⟨m,hm,e,hA,_,_⟩
  let j : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
  have hj : j+1=0 := by
    apply Fin.ext
    rw [Fin.val_add]
    simp [j,Fin.val_one,Nat.mod_eq_of_lt (show 1<m+1 by omega)]
  have hLast : G.Adj (e j) (e 0) := by simpa only [hj] using hA j
  have hBridge := (isAcyclic_iff_forall_adj_isBridge.mp hG) hLast
  have hD := (isBridge_iff.mp hBridge).2
  apply hD
  let H := G \ fromEdgeSet {s(e j,e 0)}
  have hStep (i : ℕ) (hi : i<m) :
      H.Adj (e ⟨i,by omega⟩) (e ⟨i+1,by omega⟩) := by
    have hs : (⟨i,by omega⟩ : Fin (m+1))+1=⟨i+1,by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add]
      simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<m+1 by omega),Nat.mod_eq_of_lt (show i+1<m+1 by omega)]
    have hP := hA (⟨i,by omega⟩ : Fin (m+1))
    rw [hs] at hP
    have hNe : s(e ⟨i,by omega⟩,e ⟨i+1,by omega⟩) ≠ s(e j,e 0) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
      · have heq := congrArg Fin.val (e.injective h1)
        change i=m at heq
        omega
      · have heq := congrArg Fin.val (e.injective h1)
        have heq' := congrArg Fin.val (e.injective h2)
        change i=0 at heq
        change i+1=m at heq'
        omega
    change G.Adj _ _ ∧ ¬(fromEdgeSet {s(e j,e 0)}).Adj _ _
    exact ⟨hP,fun h=>(hNe ((Set.mem_singleton_iff.mp ((fromEdgeSet_adj _).mp h).1))).elim⟩
  have reach (i : ℕ) (hi : i≤m) : H.Reachable (e 0) (e ⟨i,by omega⟩) := by
    induction i with
    | zero => exact Reachable.rfl
    | succ i ih =>
      exact (ih (by omega)).trans (hStep i (by omega)).reachable
  exact (reach m (by omega)).symm

theorem native_acyclic_has_empty_catalog (G : SimpleGraph V) (K : Finset ℕ) (hG : G.IsAcyclic) :
    forestCoreCatalogLengths G K=∅ := by
  ext C
  simp only [not_mem_empty,iff_false]
  intro hC
  exact native_acyclic_has_no_chordless_support G C hG (mem_filter.mp hC).2.2

#print axioms native_acyclic_has_no_chordless_support
end
end JSP960.CriticalQuery.FixedSample

