module

public import TrueFourCycleFreshShortPhysicalTrunkWalk
public import TrueFourCycleFreshShortBackwardsRatio
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

/-- Each state carries the entire previously used physical label list;
there is no independence premise. Only the globally bounded row sizes
for ordinary steps and the exceptional tagged step enter. -/
def offFreshBackwardTaggedCount {X Y : Type*}
    (next : X→Finset Y) (bad : X→Finset Y) (advance : X→Y→X) :
    ℕ→ℕ→X→ℕ
  | 0,_,_=>1
  | n+1,0,x=>∑ y∈bad x, offFreshBackwardTaggedCount next bad advance n n (advance x y)
  | n+1,j+1,x=>∑ y∈next x, offFreshBackwardTaggedCount next bad advance n j (advance x y)

theorem off_fresh_backward_count_virtual_tag {X Y : Type*}
    (next bad : X→Finset Y) (advance : X→Y→X)
    (U : ℕ) (hU : ∀ x,(next x).card≤U) :
    ∀ n j : ℕ,n≤j → ∀ x,offFreshBackwardTaggedCount next bad advance n j x≤U^n := by
  intro n
  induction n with
  | zero => intro j _ x; simp [offFreshBackwardTaggedCount]
  | succ n ih =>
    intro j hj x
    cases j with
    | zero => omega
    | succ j =>
      simp only [offFreshBackwardTaggedCount,pow_succ]
      calc
        _ ≤ ∑ y∈next x,U^n := Finset.sum_le_sum (fun y _=>ih j (by omega) (advance x y))
        _ = (next x).card*U^n := by simp
        _ ≤ U^n*U := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (hU x)

theorem off_fresh_backward_actual_tag_bound {X Y : Type*}
    (next bad : X→Finset Y) (advance : X→Y→X)
    (U D : ℕ) (hU : ∀ x,(next x).card≤U) (hD : ∀ x,(bad x).card≤D) :
    ∀ n j : ℕ,j<n → ∀ x,offFreshBackwardTaggedCount next bad advance n j x≤D*U^(n-1) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj x
    rw [Nat.succ_sub_one]
    cases j with
    | zero =>
      simp only [offFreshBackwardTaggedCount]
      calc
        _ ≤ ∑ y∈bad x,U^n := Finset.sum_le_sum
          (fun y _=>off_fresh_backward_count_virtual_tag next bad advance U hU n n le_rfl _)
        _ = (bad x).card*U^n := by simp
        _ ≤ D*U^n := Nat.mul_le_mul_right _ (hD x)
    | succ j =>
      have hj' : j<n := by omega
      simp only [offFreshBackwardTaggedCount]
      calc
        _ ≤ ∑ y∈next x,D*U^(n-1) := Finset.sum_le_sum (fun y _=>ih j hj' _)
        _ = (next x).card*(D*U^(n-1)) := by simp
        _ ≤ U*(D*U^(n-1)) := Nat.mul_le_mul_right _ (hU x)
        _ = D*U^n := by
          have hn : n-1+1=n := by omega
          rw [Nat.mul_left_comm U D,←pow_succ',hn]

end
end JSP960.TrueFourCycle
