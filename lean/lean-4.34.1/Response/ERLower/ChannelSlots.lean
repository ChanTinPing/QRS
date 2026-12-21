module

public import Response.ERLower.ConditionalMix
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-! Pull out one physical input index, without assuming colour symmetry
or changing the deck on the other indices. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k n : ℕ}

theorem tensor_at (m : Fin (n+1) → Probe.Law X) (i : Fin (n+1)) (f : (Fin (n+1) → X) → ℝ) :
    avg (tensor m) f =
      avg (m i) (fun x => avg (tensor (fun j => m (i.succAbove j)))
        (fun u => f (@Fin.insertNth n (fun _ => X) i x u))) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => X) i
  unfold avg
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro u _
  change (∏ j,(m j).w ((@Fin.insertNth n (fun _ => X) i x u) j))*f (@Fin.insertNth n (fun _ => X) i x u) =
      (m i).w x*((∏ j,(m (i.succAbove j)).w (u j))*f (@Fin.insertNth n (fun _ => X) i x u))
  rw [Fin.prod_univ_succAbove _ i,Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove,mul_assoc]

def moveFirst (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' i).symm

theorem moveFirst_zero (i : Fin (n+1)) : moveFirst i 0 = i := by
  simp [moveFirst]

theorem moveFirst_succ (i : Fin (n+1)) (j : Fin n) : moveFirst i j.succ = i.succAbove j := by
  change (finSuccEquiv' i).symm ((finSuccEquiv' 0) j.succ) = _
  rw [finSuccEquiv'_above (Fin.zero_le _),finSuccEquiv'_symm_some]

theorem E_move_index (u : Fin (n+1) → Letter k) (i : Fin (n+1)) (f : State k → ℝ) :
    E (List.ofFn u) f = E (u i::List.ofFn (u ∘ i.succAbove)) f := by
  rw [← E_position_permutation ((moveFirst i).ofFn_comp_perm u) f,List.ofFn_succ]
  simp [Function.comp_def,moveFirst_zero,moveFirst_succ]

theorem update_insertNth (i : Fin (n+1)) (x y : X) (u : Fin n → X) :
    Function.update (@Fin.insertNth n (fun _ => X) i x u) i y =
      @Fin.insertNth n (fun _ => X) i y u := by
  ext j
  refine Fin.succAboveCases i ?_ (fun a => ?_) j
  · simp
  · simp [Function.update_of_ne (i.succAbove_ne a)]

end Response.ERLower

#print axioms Response.ERLower.tensor_at
#print axioms Response.ERLower.E_move_index
