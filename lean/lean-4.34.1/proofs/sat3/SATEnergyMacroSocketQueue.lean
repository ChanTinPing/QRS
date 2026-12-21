module

public import SATEnergyMacroWordFactory
public import SATEnergyActualSocketQueue
@[expose] public section

/-!
# Concrete ordered owned socket lists of the repeated word factory

Owner names retain copy number and one local clause/variable ID.
Lists are deterministic local port order; one macro/position read
identifies a complete owner's word. These lists satisfy the actual
queue's uniqueness, ownership, exhaustiveness and degree inputs.
-/
noncomputable section
open scoped Classical
open Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

abbrev MacroSocket (n u : ℕ) := Slot n (u*3) ⊕ Slot n (u*3)
abbrev MacroOwner (n u p : ℕ) := Fin n × (Fin u ⊕ Fin p)

variable {n u p : ℕ} (v : Inventory p u)

def macroOwnerOf : MacroSocket n u → MacroOwner n u p
  | Sum.inl (i,s) => (i,Sum.inl (finProdFinEquiv.symm s).1)
  | Sum.inr (i,s) => (i,Sum.inr (v (finProdFinEquiv.symm s)).1)

def macroOwnerSockets : MacroOwner n u p → List (MacroSocket n u)
  | (i,Sum.inl j) => List.ofFn (fun k : Fin 3 => Sum.inl (i,finProdFinEquiv (j,k)))
  | (i,Sum.inr x) => ((List.ofFn (fun s : Fin (u*3) => s)).filter
      (fun s => decide ((v (finProdFinEquiv.symm s)).1=x))).map (fun s => Sum.inr (i,s))

theorem macroOwnerSockets_nodup (o : MacroOwner n u p) :
    (macroOwnerSockets v o).Nodup := by
  rcases o with ⟨i,j|x⟩
  · apply List.nodup_ofFn_ofInjective
    intro k l h
    exact congrArg Prod.snd (finProdFinEquiv.injective (congrArg Prod.snd (Sum.inl.inj h)))
  · apply List.Nodup.map (fun a b h => congrArg Prod.snd (Sum.inr.inj h))
    exact (List.nodup_ofFn_ofInjective Function.injective_id).filter _

theorem macroOwnerSockets_mem_iff (o : MacroOwner n u p) (s : MacroSocket n u) :
    s∈macroOwnerSockets v o ↔ macroOwnerOf v s=o := by
  rcases o with ⟨i,j|x⟩
  · rcases s with ⟨k,c⟩|⟨k,c⟩
    · obtain ⟨⟨z,h⟩,rfl⟩ := finProdFinEquiv.surjective c
      simp only [macroOwnerOf,macroOwnerSockets,List.mem_ofFn,Sum.inl.injEq,Prod.mk.injEq,
        Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
      constructor
      · rintro ⟨r,hk,hr⟩
        exact ⟨hk.symm,hr.1.symm⟩
      · rintro ⟨hk,hz⟩
        exact ⟨h,hk.symm,hz.symm,rfl⟩
    · simp [macroOwnerOf,macroOwnerSockets]
  · rcases s with ⟨k,c⟩|⟨k,c⟩
    · simp [macroOwnerOf,macroOwnerSockets,List.mem_map]
    · simp [macroOwnerOf,macroOwnerSockets,List.mem_map,List.mem_ofFn,Prod.ext_iff,and_comm,eq_comm]

theorem macroOwnerSockets_len (o : MacroOwner n u p) :
    (macroOwnerSockets v o).length≤max 3 (u*3) := by
  rcases o with ⟨i,j|x⟩
  · simp [macroOwnerSockets]
  · unfold macroOwnerSockets
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_ofFn.le.trans (le_max_right _ _))

theorem macroQueueFresh (start : SocketQueue (MacroSocket n u) (MacroOwner n u p))
    (h0 : SocketQueue.Valid (macroOwnerOf v) ∅ start) (dummy : MacroSocket n u)
    {C : Type} {rev : C → C} {col : MacroSocket n u → C} (P : Pairing rev col) (j : ℕ)
    (live : (SocketQueue.physicalQueue (macroOwnerOf v) (macroOwnerSockets v) start
      (mateTrace P (SocketQueue.scheduledSource (macroOwnerOf v) (macroOwnerSockets v) start dummy) j)).todo≠[]) :
    SocketQueue.scheduledSource (macroOwnerOf v) (macroOwnerSockets v) start dummy
      (mateTrace P (SocketQueue.scheduledSource (macroOwnerOf v) (macroOwnerSockets v) start dummy) j) ∉
    tracePins P (SocketQueue.scheduledSource (macroOwnerOf v) (macroOwnerSockets v) start dummy) j :=
  SocketQueue.actualQueue_source_fresh _ _ (macroOwnerSockets_nodup v)
    (fun a b h => (macroOwnerSockets_mem_iff v a b).mp h) start h0 dummy P j live

#print axioms macroOwnerSockets_mem_iff
#print axioms macroQueueFresh
end Response.SATModel.EnergyBridge
