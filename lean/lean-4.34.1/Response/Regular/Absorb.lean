module

public import Response.Regular.PortDivergence
public import Response.Regular.FiniteDirectional
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype B] [Fintype Ω]

theorem cost_total (p q : Ω → ℝ) (np : ∑ x, p x = 1) (nq : ∑ x, q x = 1) :
    (∑ x, cost (p x) (q x)) = ∑ x, p x * log (p x / q x) := by
  simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,np,nq,sub_add_cancel]

theorem eq_of_cost {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (zero : ∑ x, cost (p x) (q x) ≤ 0) : p = q := by
  funext x
  have h := (hellinger (hp x) (hq x)).trans ((Finset.single_le_sum
    (f:=fun y => cost (p y) (q y)) (fun y _ => cost_nonneg (hp y) (hq y))
    (Finset.mem_univ x)).trans zero)
  have e : √(p x) = √(q x) := by nlinarith
  exact sqrt_inj (hp x) (hq x).le |>.mp e

theorem eq_of_energy {H W : B → B → ℝ}
    (hx : ∀ a b, 0 ≤ H a b) (hy : ∀ a b, 0 ≤ W a b)
    (zero : (∑ a, ∑ b, (√(H a b)-√(W a b))^2) = 0) : H = W := by
  funext a b
  have h := Finset.single_le_sum (f:=fun i => ∑ j, (√(H i j)-√(W i j))^2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)
  have k := Finset.single_le_sum (f:=fun j => (√(H a j)-√(W a j))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ b)
  have e : √(H a b) = √(W a b) := by nlinarith [k.trans_eq (h.antisymm (by rw [zero]; positivity))]
  exact (sqrt_inj (hx a b) (hy a b)).mp e

/-- Sufficient finite thresholds for strictness. D denotes port
divergence, D₀ centre divergence, X weighted mass excess and G the
averaged log star normalizer. -/
theorem absorb_low {d t D D₀ E X G f w A S : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hp : 0 ≤ D) (hc : 0 ≤ D₀) (he : 0 ≤ E)
    (hf : 0 ≤ f) (edge : D ≤ 544*D₀ + S*E) (mass : X ≤ A*D)
    (star : G ≤ D₀/4 + d*t/12*E)
    (bound : f ≤ -D₀ + d*(X/2-t/6*E+w*D) + G)
    (pos : 0 ≤ A/2+w) (small : d*(A/2+w)*544 ≤ 1/4)
    (gain : d*(A/2+w)*S ≤ d*t/24) : D = 0 ∧ E = 0 := by
  have m := mul_le_mul_of_nonneg_left mass hd.le
  have p := mul_le_mul_of_nonneg_left edge (mul_nonneg hd.le pos)
  have u := mul_le_mul_of_nonneg_right small hc
  have v := mul_le_mul_of_nonneg_right gain he
  have z : D₀/2 + d*t/24*E ≤ 0 := by linarith only [m,p,u,v,star,bound,hf]
  have e : E = 0 := by
    by_contra h
    have k := mul_pos (show 0 < d*t/24 by positivity) (he.lt_of_ne (Ne.symm h))
    linarith
  rw [e,mul_zero,add_zero] at z edge
  exact ⟨by linarith,e⟩

end Response.Regular
