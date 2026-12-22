module

public import TrueFourCycleIndependentOffExposeDeficit
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical
noncomputable section
local instance {A : Type*} : DecidableEq A := Classical.decEq _

/-- The chronological repeat counter sees the root's existing labels
before any positive birth. Repeated terminal gate tips are not births. -/
def offBirthRepeats {A : Type*} (seen : Finset A) : List A → ℕ
  | [] => 0
  | x::L => (if x∈seen then 1 else 0) + offBirthRepeats (insert x seen) L

theorem off_birth_repeats_exact {A : Type*} (L : List A) :
    ∀ seen : Finset A,
      offBirthRepeats seen L+(seen ∪ L.toFinset).card = seen.card+L.length := by
  induction L with
  | nil => intro seen; simp [offBirthRepeats]
  | cons x L ih =>
    intro seen
    have hSet : (insert x seen) ∪ L.toFinset = seen ∪ (x::L).toFinset := by
      ext y
      simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
      tauto
    have h := ih (insert x seen)
    rw [hSet] at h
    by_cases hx : x∈seen
    · have hx' : insert x seen=seen := Finset.insert_eq_of_mem hx
      rw [hx'] at h
      simp only [offBirthRepeats,ite_eq_left hx,List.length_cons,hx']
      omega
    · rw [Finset.card_insert_of_notMem hx] at h
      simp only [offBirthRepeats,ite_eq_right hx,zero_add,List.length_cons]
      omega

end
end JSP960.TrueFourCycle
