module

public import SATEnergyFiniteGardenTable
public import SATEnergyNominalQueueStep
public import Mathlib.Data.List.FinRange
@[expose] public section

/-! The nominal tree lists variable sockets in physical table order,
not in the order of the retained word. They are a permutation even
after the *entering index* is removed. Work before taking colours: two
different ports carrying one colour remain distinct throughout. -/
noncomputable section
open scoped Classical
open Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

variable {V A : Type} {u : ℕ} {degree : V → ℕ}
variable (e : Fin (u*3) ≃ OrderedVariablePorts degree)

def physicalIndex (v : V) (j : Fin (degree v)) : Fin (u*3) := e.symm ⟨v,j⟩

theorem index_inj (v : V) : Function.Injective (physicalIndex e v) := by
  intro i j h
  have hh : (⟨v,i⟩ : OrderedVariablePorts degree) = ⟨v,j⟩ := e.symm.injective h
  exact eq_of_heq (Sigma.mk.inj hh).2

theorem physical_index_perm (v : V) (j : Fin (degree v)) :
    List.Perm
      (((List.finRange (u*3)).filter (fun t => decide ((e t).1 = v))).filter
        (fun t => decide (t ≠ physicalIndex e v j)))
      (((List.finRange (degree v)).filter (fun i => decide (i ≠ j))).map
        (physicalIndex e v)) := by
  apply (List.perm_ext_iff_of_nodup
    (((List.nodup_finRange _).filter _).filter _)
    (((List.nodup_finRange _).filter _).map (index_inj e v))).mpr
  intro t
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨ht,hn⟩
    obtain ⟨i,hi⟩ : ∃ i, physicalIndex e v i = t := by
      apply (show (∃ i, e t = (⟨v,i⟩ : OrderedVariablePorts degree)) →
        ∃ i, physicalIndex e v i = t from fun ⟨i,hi⟩ =>
          ⟨i,by rw [physicalIndex,← hi,e.symm_apply_apply]⟩)
      generalize e t = z at ht ⊢
      rcases z with ⟨w,i⟩
      change w = v at ht
      subst w
      exact ⟨i,rfl⟩
    exact ⟨i,fun hij => hn (hi.symm.trans (congrArg _ hij)),hi⟩
  · rintro ⟨i,hij,rfl⟩
    exact ⟨by simp [physicalIndex],fun h => hij (index_inj e v h)⟩

variable [Fintype V]
variable (l : Ports u → A) (r : OrderedVariablePorts degree → A) (sg : A → Bool)
  (h : ∀ a, Nat.card {k // l k=a}=Nat.card {k // r k=a})

abbrev balancedPhysical := finProdFinEquiv.symm.trans (balancedSocketEquiv l r h)

theorem nominal_variable_children (v : V) (j : Fin (degree v)) (d : ℕ) :
    let E := balancedPhysical l r h
    let I := inventoryOfBalancedWords degree l r sg h
    let pos := physicalIndex E v j
    List.Perm (nominalChildren I (true,PUnit.unit,pos) (d+1))
      (((List.finRange (degree v)).filter (fun i => decide (i ≠ j))).map
        (fun i => ((true,PUnit.unit,physicalIndex E v i), d))) := by
  let E := balancedPhysical l r h
  let pos := physicalIndex E v j
  let I := inventoryOfBalancedWords degree l r sg h
  have he : (E pos).1 = v := by simp [pos,physicalIndex]
  have hf : ∀ t, (I (finProdFinEquiv.symm t)).1 = Fintype.equivFin V (E t).1 :=
    fun _ => rfl
  have hp := (physical_index_perm E v j).map (fun k => ((true,PUnit.unit,k),d))
  change List.Perm (nominalChildren I (true,PUnit.unit,pos) (d+1))
      (((List.finRange (degree v)).filter (fun i => decide (i ≠ j))).map
        (fun i => ((true,PUnit.unit,physicalIndex E v i), d)))
  have hfn : (List.ofFn fun k : Fin (u*3) => k) = List.finRange (u*3) := rfl
  simpa only [nominalChildren,localMarks,Nat.succ_ne_zero,ite_false,ite_true,hfn,
    List.filter_map,Function.comp_def,List.map_map,ne_eq,Prod.mk.injEq,true_and,
    Nat.add_sub_cancel,hf,Equiv.apply_eq_iff_eq,he] using hp

#print axioms physical_index_perm
#print axioms nominal_variable_children
end Response.SATModel.EnergyBridge.WindowTrace
