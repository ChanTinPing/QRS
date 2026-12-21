module

public import TrueFourCycleEffectiveOccupiedClosedRepeatBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveWalkPinAt : List (Matrix I I ℝ)→ℕ→I→I→I→ℝ
  | Ms,0,x,u,v => if u=x then effectiveOrderedWalkEntry Ms u v else 0
  | [],_+1,_,_,_ => 0
  | M::Ms,k+1,x,u,v => ∑ w,M u w*effectiveWalkPinAt Ms k x w v

theorem effective_walk_pin_at_factor (Ms : List (Matrix I I ℝ)) (k : ℕ) (hk : k≤Ms.length)
    (x u v : I) :
    effectiveWalkPinAt Ms k x u v =
      effectiveOrderedWalkEntry (Ms.take k) u x*effectiveOrderedWalkEntry (Ms.drop k) x v := by
  induction Ms generalizing k u with
  | nil =>
    have hk0 : k=0 := by simpa using hk
    subst k
    by_cases he : u=x <;> simp [effectiveWalkPinAt,effectiveOrderedWalkEntry,he]
  | cons M Ms ih =>
    cases k with
    | zero => by_cases he : u=x <;> simp [effectiveWalkPinAt,effectiveOrderedWalkEntry,he]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [effectiveWalkPinAt,List.take_succ_cons,List.drop_succ_cons,effectiveOrderedWalkEntry]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [ih k (by omega) w]
      ring

def effectiveWalkRepeatPair : List (Matrix I I ℝ)→ℕ→ℕ→I→I→I→ℝ
  | Ms,0,j,x,u,v => if u=x then effectiveWalkPinAt Ms j x u v else 0
  | [],_+1,_,_,_,_ => 0
  | M::Ms,i+1,j,x,u,v => ∑ w,M u w*effectiveWalkRepeatPair Ms i j x w v

/-- The second index is the separation from the first repeat. -/
theorem effective_walk_repeat_pair_factor (Ms : List (Matrix I I ℝ)) (i j : ℕ)
    (hk : i+j≤Ms.length) (x u v : I) :
    effectiveWalkRepeatPair Ms i j x u v =
      effectiveOrderedWalkEntry (Ms.take i) u x*
        effectiveOrderedWalkEntry ((Ms.drop i).take j) x x*
          effectiveOrderedWalkEntry ((Ms.drop i).drop j) x v := by
  induction Ms generalizing i u with
  | nil =>
    have hi : i=0 := by simpa using show i≤([] : List (Matrix I I ℝ)).length by omega
    have hj : j=0 := by simpa using show j≤([] : List (Matrix I I ℝ)).length by omega
    subst i
    subst j
    by_cases hux : u=x <;> simp [effectiveWalkRepeatPair,effectiveWalkPinAt,effectiveOrderedWalkEntry,hux]
  | cons M Ms ih =>
    cases i with
    | zero =>
      by_cases he : u=x
      · subst u
        rw [effectiveWalkRepeatPair,effective_walk_pin_at_factor _ j (by omega)]
        simp [effectiveOrderedWalkEntry]
      · simp [effectiveWalkRepeatPair,effectiveOrderedWalkEntry,he]
    | succ i =>
      simp only [List.length_cons] at hk
      simp only [effectiveWalkRepeatPair,List.take_succ_cons,List.drop_succ_cons,effectiveOrderedWalkEntry]
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [ih i (by omega) w]
      ring

theorem effective_closed_repeat_pair_operator (Ms : List (Matrix I I ℝ)) (i j : ℕ)
    (hk : i+j≤Ms.length) (C : Matrix I I ℝ) :
    (∑ u,∑ v,∑ x,C v u*effectiveWalkRepeatPair Ms i j x u v) =
      ∑ x,(effectiveOrderedWalkEntry ((Ms.drop i).take j) x x)*
        ((((Ms.drop i).drop j).prod*C*(Ms.take i).prod) x x) := by
  simp_rw [effective_walk_repeat_pair_factor Ms i j hk]
  calc
    _ = ∑ u,∑ v,∑ x,C v u*effectiveOrderedWalkEntry (Ms.take i) u x*
      effectiveOrderedWalkEntry ((Ms.drop i).take j) x x*effectiveOrderedWalkEntry ((Ms.drop i).drop j) x v := by
      refine Finset.sum_congr rfl (fun u _=>Finset.sum_congr rfl (fun v _=>Finset.sum_congr rfl (fun x _=>?_)))
      ring
    _ = _ := by
      simpa only [effective_ordered_walk_entry_eq_product] using
        effective_closed_repeating_word_exact (Ms.take i) ((Ms.drop i).take j) ((Ms.drop i).drop j) C

#print axioms effective_closed_repeat_pair_operator
end
end JSP960.TrueFourCycle

