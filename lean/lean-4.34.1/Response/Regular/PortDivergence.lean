module

public import Response.Regular.EdgeEntropy
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {B Ω : Type*} [Fintype Ω] [Fintype B]

/-- Finite absorption for Warning II (3) from a sparse centre-to-port
displacement. The sole log cap refers to the planted edge law. -/
theorem port_divergence (p q : Ω → ℝ) (F W : B → Ω → ℝ) (s : Ω → Finset B)
    (r μ r₀ μ₀ : B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hw : ∀ b x, 0 ≤ W b x) (dom : ∀ b x, (p x-q x)^2 ≤ W b x * cost (p x) (q x))
    (supp : ∀ b x, b ∉ s x → F b x = 0)
    {R : ℝ} (hr : 0 ≤ R) (bound : ∀ b, ∑ x, W b x * F b x ^ 2 ≤ R)
    {k : ℕ} (size : ∀ x, (s x).card ≤ k)
    {v : ℝ} (hv : 0 < v) (base : ∀ b, v ≤ μ b)
    (pos : ∀ b, 0 ≤ r b) (pos₀ : ∀ b, 0 ≤ r₀ b)
    (one : ∀ b, μ b ≤ 2*μ₀ b) (two : ∀ b, μ₀ b ≤ 2*μ b)
    (eq : ∀ b, r b - μ b - (r₀ b - μ₀ b) = ∑ x, (p x-q x)*F b x)
    (nr : ∑ a, r a = 1) (nm : ∑ a, μ a = 1)
    (H K : B → B → ℝ) {U L d : ℝ} (hd : 0 ≤ d) (hl : 1 ≤ L)
    (hx : ∀ a b, 0 ≤ H a b)
    (hk : ∀ a b, 0 ≤ K a b) (hu : ∀ a b, K a b ≤ U)
    (support : ∀ a b, K a b = 0 → H a b = 0)
    (cap : ∀ a b, log (H a b / (K a b*(μ a*μ b))) ≤ L)
    (feasible : (∑ x, cost (p x) (q x)) ≤
      d/2 * ∑ a, ∑ b, cost (H a b) (K a b*(μ a*μ b)))
    (small : (4/v)*R*k*(d/2)*(520*U) ≤ 1/2) :
    (∑ a, cost (r a) (μ a)) ≤ 544*(∑ a, cost (r₀ a) (μ₀ a)) +
      (4/v)*R*k*d*(260*L)*(∑ a, ∑ b, (√(H a b)-√(K a b*(r a*r b)))^2) := by
  have hm (a) := hv.trans_le (base a)
  have c := centre_transfer p q F W s r μ r₀ μ₀ hp hq hw dom supp hr bound size hv base
    pos pos₀ one two eq
  have m := edge_entropy pos hm nr nm H K hl hx hk hu support cap
  have h := feasible.trans (mul_le_mul_of_nonneg_left m (show 0 ≤ d/2 by positivity))
  have g := mul_le_mul_of_nonneg_left h (show 0 ≤ (4/v)*R*k by positivity)
  have b := mul_le_mul_of_nonneg_right small
    (Finset.sum_nonneg (s:=Finset.univ) fun a _ => cost_nonneg (pos a) (hm a))
  linarith only [c,g,b]

end Response.Regular
