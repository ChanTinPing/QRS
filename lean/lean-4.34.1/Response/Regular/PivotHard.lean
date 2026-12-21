module

public import Response.Regular.TapeSignals
public import Response.Regular.GoodWord
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

theorem hard_word (room : 2*Fintype.card C ≤ n) (a : C) :
    ∃ x : Fin n → Option C, (∀ i, x i ≠ some a) ∧
      ∀ j, j ≠ a → ∃ p q, p ≠ q ∧ x p = some j ∧ x q = some j := by
  obtain ⟨e⟩ : Nonempty ((C × Bool) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using room)
  let x := fun i => if h : ∃ j, e j = i then
    (if h.choose.1 = a then none else some h.choose.1) else none
  refine ⟨x,?_,?_⟩
  · intro i
    unfold x
    split_ifs <;> simp_all
  · intro j ne
    have r (b : Bool) : x (e (j,b)) = some j := by
      have h : ∃ u, e u = e (j,b) := ⟨_,rfl⟩
      simp only [x,dite_eq_left h,e.injective h.choose_spec,ne,↓reduceIte]
    exact ⟨e (j,false),e (j,true),fun h => by simpa using e.injective h,r _,r _⟩

theorem hard_pivot (a : C) {x : Fin n → Option C} (miss : ∀ i, x i ≠ some a)
    (twice : ∀ j, j ≠ a → ∃ p q, p ≠ q ∧ x p = some j ∧ x q = some j)
    (b : Option C) (ok : allowed (some a) b) :
    let w : Fin (n+1) → Option C := Fin.cons b x
    1 ≤ (absent (hardSet C) w).card ∧ ∀ i, signal (without w i) = some a := by
  intro w
  have no (i) : w i ≠ some a := by
    cases i using Fin.cases
    · exact ok
    · rename_i j; simpa [w] using miss j
  have hv := (viable_iff w).mpr ⟨a,no⟩
  refine ⟨hv,fun i => (signal_hard _ (valid_without w i hv) a).mpr ?_⟩
  intro c
  refine ⟨?_,fun h j => h.symm ▸ no _⟩
  intro h
  by_contra ne
  obtain ⟨p,q,d,u,v⟩ := twice c ne
  have aux (l : Fin n) (e : x l = some c) : l.succ = i := by
    by_contra f
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq f
    apply h j
    simp [without,hj,w,e]
  exact d (Fin.succ_injective _ ((aux _ u).trans (aux _ v).symm))

end Response.Regular.Pivot
