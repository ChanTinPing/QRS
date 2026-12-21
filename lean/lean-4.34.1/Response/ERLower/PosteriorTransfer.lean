module

public import Response.ER.Posterior
@[expose] public section

open Finset Real Response.ER
open scoped Classical
noncomputable section
namespace Response.ERLower

variable {G W : Type} [Fintype G] [Fintype W]

/-- In the physical planted experiment the two samples are conditionally
independent given the observed graph, not independent replicates of the graph.
A positive mixed-count gap survives the posterior tilt. -/
theorem suppress_mixed_posterior {p : G → W → ℝ} {q : G → ℝ} {n S δ : ℝ}
    (hp : ∀ g w, 0 ≤ p g w)
    (hq : ∀ g, 0 ≤ q g) (ht : ∑ g, q g = 1)
    (B : G → W → W → Prop)
    (hplant : ∀ g x y, B g x y →
      p g x ≤ q g * exp (n * (-S + δ/4)) ∧ p g y ≤ q g * exp (n * (-S + δ/4)))
    (hmix : ∑ g, q g * Posterior.pairs B g ≤ exp (n * (2*S - δ))) :
    ∑ g, Posterior.submass p B g ≤ exp (-(n*δ/4)) := by
  apply Posterior.weighted hp hq ht B hplant hmix _ (exp_pos _).le
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  ring_nf
  exact le_rfl

/-- Each atypical hidden record is charged once per replica. The observed
marginal may assign zero mass to individual observations. -/
theorem posterior_typical_filter {p : G → W → ℝ}
    (hp : ∀ g w, 0 ≤ p g w) (E : G → W → Prop) (B : G → W → W → Prop) :
    ∑ g, Posterior.submass p B g ≤
    (∑ g, Posterior.submass p (fun g x y => B g x y ∧ E g x ∧ E g y) g) +
    2 * (∑ g, ∑ x, if E g x then 0 else p g x) := by
  have hsym (g : G) (x y : W) : Posterior.joint p g x y = Posterior.joint p g y x := by
    unfold Posterior.joint
    rw [mul_comm (p g x)]
  have hj (g : G) (x y : W) : 0 ≤ Posterior.joint p g x y :=
    div_nonneg (mul_nonneg (hp g x) (hp g y)) (sum_nonneg fun w _ => hp g w)
  have hl (g : G) :
      (∑ x, ∑ y, if E g x then 0 else Posterior.joint p g x y) =
      ∑ x, if E g x then 0 else p g x := by
    apply sum_congr rfl
    intro x _
    split <;> simp_all [Posterior.total hp g x]
  have hr (g : G) :
      (∑ x, ∑ y, if E g y then 0 else Posterior.joint p g x y) =
      ∑ x, if E g x then 0 else p g x := by
    rw [sum_comm]
    rw [← hl g]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro x _
    rw [hsym g x y]
  have hpoint (g : G) :
      Posterior.submass p B g ≤
        Posterior.submass p (fun g x y => B g x y ∧ E g x ∧ E g y) g +
        (∑ x, ∑ y, if E g x then 0 else Posterior.joint p g x y) +
        (∑ x, ∑ y, if E g y then 0 else Posterior.joint p g x y) := by
    unfold Posterior.submass
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases hB : B g x y <;> by_cases hx : E g x <;> by_cases hy : E g y <;>
      simp [hB,hx,hy,hj g x y]
  have hs := sum_le_sum (s := (univ : Finset G)) (fun g _ => hpoint g)
  simp only [sum_add_distrib,hl,hr] at hs
  linarith only [hs]

end Response.ERLower

#print axioms Response.ERLower.suppress_mixed_posterior
#print axioms Response.ERLower.posterior_typical_filter
