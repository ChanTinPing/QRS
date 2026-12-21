module

public import Response.Regular.ChannelConditional
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def rest (p : ℝ) (a b : Option C) (v : Labels C → ℝ)
    (y : Option C) (x : Fin n → Option C) :=
  if gives (oneTail y x) a then
    plantedLetter C p y * wordMass (plantedLetter C p) x * v (signal (oneTail b x),y) else 0

theorem action (g : FixedInput C (n+1) p) (a b : Option C) (ok : allowed a b)
    (v : Labels C → ℝ) :
    (Slot.step C (n+1) p *ᵥ v) (b,a) =
      (∑ y, ∑ x : Fin n → Option C, rest p a b v y x) /
        (Z p (Fintype.card C) (n+1) * plantedLetter C p a) := by
  rw [conditional g a b ok,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Option C)),
    Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have e : portPair (oneTail b (oneTail y x)) (Fin.succ 0) = (signal (oneTail b x),y) := by
    rw [portPair,tail_one]
    simp [oneTail]
  change weighted p a b v (oneTail y x) = _
  rw [weighted,e,rest,show wordMass (plantedLetter C p) (oneTail y x) = _
    from word_head _ y x]

theorem erased (x : Fin n → Option C) (b : Option C) :
    absent (hardSet C) (oneTail b x) = (absent (hardSet C) x).erase b := by
  rw [unmarked _ 0,tail_zero]
  simp [oneTail]

theorem absent_none (x : Fin n → Option C) :
    absent (hardSet C) (oneTail none x) = absent (hardSet C) x := by
  rw [erased,erase_eq_of_notMem]
  simp [absent,hardSet]

theorem gives_pair (x : Fin n → Option C) (i : C) (b : Option C) :
    gives (oneTail b x) (some i) ↔
      (some i ≠ b ∧ (absent (hardSet C) x = {some i} ∨ absent (hardSet C) x = {some i,b})) := by
  rw [gives,erased]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have a := (show some i ∈ (absent (hardSet C) x).erase b by rw [h]; simp)
      exact (mem_erase.mp a).1
    by_cases t : b ∈ absent (hardSet C) x
    · right
      rw [← insert_erase t,h,pair_comm]
    left
    rwa [erase_eq_of_notMem t] at h
  · rintro ⟨h,e|e⟩
    · rw [e,erase_eq_of_notMem (by simp [Ne.symm h])]
    rw [e,pair_comm,erase_insert (by simp [Ne.symm h])]

end Response.Regular.Channel
