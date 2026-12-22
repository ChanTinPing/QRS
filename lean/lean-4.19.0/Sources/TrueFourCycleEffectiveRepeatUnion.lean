module

public import TrueFourCycleEffectiveRepeatPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def effectiveWalkRepeatAny : List (Matrix V V ℝ)→V→List V→ℝ
  | [],_,_ => 0
  | M::Ms,u,seen => ∑ v,M u v*
      (if v∈seen then effectiveWalkMass Ms v else effectiveWalkRepeatAny Ms v (v::seen))

theorem effective_walk_repeat_at_nonneg (Ms : List (Matrix V V ℝ))
    (h0 : ∀ M∈Ms,∀ u v,0≤M u v) (j : ℕ) (u : V) (seen : List V) :
    0≤effectiveWalkRepeatAt Ms j u seen := by
  have hMass (Ts : List (Matrix V V ℝ)) (hT : ∀ M∈Ts,∀ u v,0≤M u v) (u : V) :
      0≤effectiveWalkMass Ts u := by
    induction Ts generalizing u with
    | nil => simp [effectiveWalkMass]
    | cons M Ms ih =>
      exact sum_nonneg fun v _=>mul_nonneg (hT M (by simp) u v) (ih (fun A ha=>hT A (by simp [ha])) v)
  induction Ms generalizing j u seen with
  | nil => simp [effectiveWalkRepeatAt]
  | cons M Ms ih =>
    have hm := h0 M (by simp)
    have hT : ∀ A∈Ms,∀ u v,0≤A u v := fun A ha=>h0 A (by simp [ha])
    cases j with
    | zero => exact sum_nonneg fun v _=>mul_nonneg (hm u v) (hMass Ms hT v)
    | succ j => exact sum_nonneg fun v _=>mul_nonneg (hm u v) (ih hT j v (v::seen))

theorem effective_walk_repeat_union (Ms : List (Matrix V V ℝ))
    (h0 : ∀ M∈Ms,∀ u v,0≤M u v) (u : V) (seen : List V) :
    effectiveWalkRepeatAny Ms u seen≤∑ j∈range Ms.length,effectiveWalkRepeatAt Ms j u seen := by
  induction Ms generalizing u seen with
  | nil => simp [effectiveWalkRepeatAny]
  | cons M Ms ih =>
    have hm := h0 M (by simp)
    have hT : ∀ A∈Ms,∀ u v,0≤A u v := fun A ha=>h0 A (by simp [ha])
    have hD (v : V) : (if v∈seen then effectiveWalkMass Ms v
        else effectiveWalkRepeatAny Ms v (v::seen)) ≤
        (if v∈seen then effectiveWalkMass Ms v else 0) +
          ∑ j∈range Ms.length,effectiveWalkRepeatAt Ms j v (v::seen) := by
      by_cases he : v∈seen
      · simp only [he,ite_true,le_add_iff_nonneg_right]
        exact sum_nonneg fun j _=>effective_walk_repeat_at_nonneg Ms hT j v (v::seen)
      · simpa [he] using ih hT v (v::seen)
    simp only [List.length_cons,sum_range_succ']
    calc
      _ ≤ ∑ v,M u v*((if v∈seen then effectiveWalkMass Ms v else 0) +
            ∑ j∈range Ms.length,effectiveWalkRepeatAt Ms j v (v::seen)) :=
        sum_le_sum fun v _=>mul_le_mul_of_nonneg_left (hD v) (hm u v)
      _ = _ := by
        simp only [mul_add,sum_add_distrib,mul_sum,effectiveWalkRepeatAt]
        rw [add_comm,show (∑ v, ∑ j ∈ range Ms.length,
            M u v * effectiveWalkRepeatAt Ms j v (v::seen)) =
          ∑ j ∈ range Ms.length,∑ v,M u v*effectiveWalkRepeatAt Ms j v (v::seen) by rw [sum_comm]]
        congr 1
        simp_rw [mul_ite,mul_zero,←List.mem_toFinset]
        rw [sum_ite_mem,univ_inter]

theorem effective_walk_repeat_whole_word (Ms : List (Matrix V V ℝ)) {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q)
    (h0 : ∀ M∈Ms,∀ u v,0≤M u v)
    (hentry : ∀ M∈Ms,∀ u v,M u v≤q) (hrow : ∀ M∈Ms,∀ u,(∑ v,M u v)≤p)
    (u : V) (seen : List V) :
    effectiveWalkRepeatAny Ms u seen≤(Ms.length:ℝ)*(seen.length+Ms.length)*q*p^(Ms.length-1) := by
  refine (effective_walk_repeat_union Ms h0 u seen).trans ?_
  calc
    _ ≤ ∑ _j∈range Ms.length,((seen.length+Ms.length:ℕ):ℝ)*q*p^(Ms.length-1) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      refine (effective_walk_repeat_at_bound Ms hp hq h0 hentry hrow j hj' u seen).trans ?_
      gcongr
    _ = _ := by simp [mul_assoc]

#print axioms effective_walk_repeat_whole_word
end
end JSP960.TrueFourCycle
