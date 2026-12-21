module

public import Response.Regular.LowRobust
public import Response.Regular.Classify
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {A X V E : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : ℕ}

def labels (φ : E × Bool ≃ V × Fin (n+1)) (f : X → Fin (n+1) → A) (x : V → X) :=
  fun i => f (x (φ i).1) (φ i).2

omit [DecidableEq V] [DecidableEq E] in
theorem label_type (φ : E × Bool ≃ V × Fin (n+1)) (f : X → Fin (n+1) → A)
    {x : V → X} {l : Probe.Law X} (ht : Typical V l (histogram x)) :
    Typical (E × Bool) (inducedLaw f l) (histogram (labels φ f x)) := by
  unfold labels
  rw [hist_join]
  exact joined_type f ht φ

theorem type_bound (φ : E × Bool ≃ V × Fin (n+1)) (f : X → Fin (n+1) → A)
    (τ : A → A) (inv : Function.Involutive τ) (l : Probe.Law X)
    (sym : ∀ a, (inducedLaw f l).w (τ a) = (inducedLaw f l).w a)
    (s : Finset (V → X)) {t : X → ℕ} (ht : Typical V l t)
    (same : ∀ x ∈ s, histogram x = t) :
    (∑ x ∈ s, matching τ (labels φ f x)) ≤
      (((n+1:ℕ):ℝ)*Fintype.card V+1)^Fintype.card A *
      exp (Fintype.card V * (entropy l - ((n+1:ℕ):ℝ)/2 * entropy (inducedLaw f l))) := by
  have count : (s.card:ℝ) ≤ ways V t := by
    rw [ways,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun x h => mem_filter.mpr ⟨mem_univ _,same x h⟩)
  have size : 2*(Fintype.card E:ℝ) = ((n+1:ℕ):ℝ)*Fintype.card V := by
    have e := Fintype.card_congr φ
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
      mul_comm (Fintype.card E),mul_comm (Fintype.card V)] at e
    exact_mod_cast e
  let R := (2*Fintype.card E+1:ℝ)^Fintype.card A *
    exp (-(Fintype.card E:ℝ)*entropy (inducedLaw f l))
  calc
    _ ≤ ∑ _x ∈ s, R := by
      refine sum_le_sum fun x h => (match_bounds (inducedLaw f l) τ inv sym _
        (label_type φ f ?_)).1
      rw [same x h]
      exact ht
    _ ≤ exp (Fintype.card V * entropy l) * R := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count.trans (ways_bounds l ht).2) (by unfold R; positivity)
    _ = _ := by
      unfold R
      rw [mul_left_comm,← exp_add,size]
      congr 2
      linarith only [congrArg (fun r => r * entropy (inducedLaw f l)) size]

end Response.Regular.Low
