module

public import Response.SATModel.Mask
@[expose] public section

/-!
A real clause costs one extra violation exactly when every one of its
literals is false in all old minimizers. Activating one soft literal
costs at most that much. In particular no charge is counted twice.
-/
noncomputable section
namespace Response.SATModel.Upper
open Finset
open scoped BigOperators Classical

abbrev Cost (n : ℕ) := Assignment n → ℕ
abbrev Flags (n : ℕ) := Mask (Lit n)
abbrev Priors (n : ℕ) := Profile (Lit n)

variable {n m : ℕ}

def fee (C : Cost n) (S : Flags n) (ξ : Assignment n) : ℕ :=
  C ξ + ∑ i, if S (i,!ξ i) then 1 else 0

def best (C : Cost n) (S : Flags n) : ℕ :=
  univ.inf' univ_nonempty (fee C S)

def charge (C : Cost n) (c : Clause n) : Cost n :=
  fun ξ => (if ∀ i, ξ (c i).1 ≠ (c i).2 then 1 else 0) + C ξ

def locked (C : Cost n) (S : Flags n) (l : Lit n) : Prop :=
  ∀ ξ, fee C S ξ = best C S → ξ l.1 ≠ l.2

theorem best_le (C : Cost n) (S : Flags n) (ξ : Assignment n) :
    best C S ≤ fee C S ξ := inf'_le _ (mem_univ ξ)

theorem chosen (C : Cost n) (S : Flags n) : ∃ ξ, fee C S ξ = best C S := by
  obtain ⟨ξ,_,h⟩ := exists_mem_eq_inf' univ_nonempty (fee C S)
  exact ⟨_,h.symm⟩

theorem best_off (F : Formula n m) : best (violations F) (fun _ => false) = opt F := by
  have h : fee (violations F) (fun _ => false) = violations F := by
    funext ξ
    simp [fee]
  rw [best,h,opt]

theorem charge_insert (F : Formula n m) (c : Clause n) :
    charge (violations F) c = violations (insertClause c F) :=
  funext fun ξ => (violations_insert c F ξ).symm

theorem charge_fee (C : Cost n) (S : Flags n) (c : Clause n) (ξ : Assignment n) :
    fee (charge C c) S ξ =
      (if ∀ i, ξ (c i).1 ≠ (c i).2 then 1 else 0) + fee C S ξ := by
  simp only [charge,fee,add_assoc]

theorem charge_best (C : Cost n) (S : Flags n) (c : Clause n) :
    best (charge C c) S = best C S + if ∀ i, locked C S (c i) then 1 else 0 := by
  apply le_antisymm
  · split
    · obtain ⟨ξ,hξ⟩ := chosen C S
      refine (best_le _ _ ξ).trans ?_
      rw [charge_fee,hξ]
      split <;> omega
    · rename_i h
      simp only [locked,not_forall,not_not] at h
      obtain ⟨i,ξ,hξ,ht⟩ := h
      refine (best_le _ _ ξ).trans ?_
      rw [charge_fee,hξ,ite_eq_right (fun a => a i ht)]
      omega
  · obtain ⟨ξ,hξ⟩ := chosen (charge C c) S
    rw [← hξ,charge_fee]
    have h := best_le C S ξ
    by_cases h' : fee C S ξ = best C S
    · split
      · rename_i hl
        rw [ite_eq_left (fun i => hl i ξ h')]
        omega
      · omega
    · split <;> omega

theorem switch_fee (C : Cost n) (S : Flags n) (l : Lit n) (ξ : Assignment n) :
    fee C (switchOn l S) ξ ≤ fee C S ξ + if ξ l.1 ≠ l.2 then 1 else 0 := by
  unfold fee
  rw [add_assoc]
  apply Nat.add_le_add_left
  let f := fun i : Fin n => if i = l.1 then (if ξ l.1 ≠ l.2 then 1 else 0) else 0
  rw [← show ∑ i, f i = if ξ l.1 ≠ l.2 then 1 else 0 by simp [f],← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : (i,!ξ i) = l
  · subst l
    simp [switchOn,f]
  · rw [switchOn,Function.update_of_ne h]
    omega

theorem switch_best (C : Cost n) (S : Flags n) (l : Lit n) :
    best C (switchOn l S) ≤ best C S + if locked C S l then 1 else 0 := by
  split
  · obtain ⟨ξ,hξ⟩ := chosen C S
    refine (best_le _ _ ξ).trans ((switch_fee _ _ _ _).trans ?_)
    rw [hξ]
    split <;> omega
  · rename_i h
    simp only [locked,not_forall,not_not] at h
    obtain ⟨ξ,hξ,hl⟩ := h
    refine (best_le _ _ ξ).trans ((switch_fee _ _ _ _).trans ?_)
    simp [hξ,hl]

theorem prod_locked (C : Cost n) (S : Flags n) (c : Clause n) :
    triple (fun S l => test (locked C S l)) c S = test (∀ i, locked C S (c i)) := by
  unfold triple
  by_cases h : ∀ i, locked C S (c i)
  · simp [test,h]
  · rw [show test (∀ i, locked C S (c i)) = 0 by simp [test,h]]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [test,hi])

def clash (s : Bool → Bool) : ℕ := if s true ∧ s false then 1 else 0

theorem best_blank (S : Flags n) : best 0 S = ∑ i, clash (fun b => S (i,b)) := by
  apply le_antisymm
  · refine (best_le _ _ (fun i => S (i,true))).trans ?_
    simp only [fee,Pi.zero_apply,zero_add]
    refine sum_le_sum fun i _ => ?_
    rcases Bool.eq_false_or_eq_true (S (i,true)) with ht|ht <;>
      rcases Bool.eq_false_or_eq_true (S (i,false)) with hf|hf <;> simp [clash,ht,hf]
  · obtain ⟨ξ,hξ⟩ := chosen 0 S
    rw [← hξ]
    simp only [fee,Pi.zero_apply,zero_add]
    refine sum_le_sum fun i _ => ?_
    cases hz : ξ i <;> rcases Bool.eq_false_or_eq_true (S (i,true)) with ht|ht <;>
      rcases Bool.eq_false_or_eq_true (S (i,false)) with hf|hf <;> simp [clash,ht,hf]

#print axioms charge_best
#print axioms switch_best
#print axioms best_blank

end Response.SATModel.Upper
