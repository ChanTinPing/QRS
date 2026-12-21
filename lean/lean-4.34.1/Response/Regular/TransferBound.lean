module

public import Response.Regular.DerivativeSum
public import Response.Regular.SplitTransfer
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem transfer_bound {d β u A : ℝ} {v : Labels C → Labels C → ℝ}
    {μ V E : Labels C → ℝ} (a : Labels C)
    (ha : 20000000 ≤ A) (nn : ∀ a, 0 ≤ V a) (en : ∀ a, 0 ≤ E a)
    (ev : ∀ a, E a ≤ 2*V a) (zero : ∀ a, ∑ b, v a b = 0)
    (h : SoftLines v V E (lineEps (Fintype.card C))) :
    let k := (Fintype.card C:ℝ)
    let z := reciprocalRoot k
    2 ≤ k → 4 ≤ log k → 0 ≤ d → d ≤ 4*k*log k → 0 ≤ β → β ≤ 2/(k*(k-1)) →
    (∀ b, 0 ≤ μ b) → (∀ b, μ b ≤ 4/k^2) → 1/(32*k^2) ≤ u →
    |d*transferRow β μ v a/u| ≤ derivativeBase A k*z*V a +
      derivativeBase A k*z^2*maskSize z V a + derivativeCap A k*E a := by
  intro k z hk hl hd hd' hb hb' mn mh floor
  have ht : 1 ≤ k := by linarith
  obtain ⟨wn,we,_⟩ := line_epsilon hk hl
  let X : Labels C := (none,a.2)
  let Y : Labels C := (a.1,none)
  let W : Labels C := (none,none)
  have x := single_jump ht wn we nn en ev zero h Prod.fst (Or.inl rfl) a X rfl
    (fun e => Prod.ext e.symm rfl)
  have y := single_jump ht wn we nn en ev zero h Prod.snd (Or.inr rfl) a Y (by simp [Y,hardPair])
    (fun e => Prod.ext rfl e.symm)
  have w := double_jump ht nn h a
  have cf (b) := switch_coefficients hk hd hd' hb hb' (mn b) (mh b) floor
  have m {q p x r : ℝ} (n : 0 ≤ q) (g : q ≤ p) (v : |x| ≤ r) : |q*x| ≤ p*r := by
    rw [abs_mul,abs_of_nonneg n]
    exact mul_le_mul g v (abs_nonneg _) (n.trans g)
  have cx := m (cf X).1 (cf X).2.1 x
  have cy := m (cf Y).1 (cf Y).2.1 y
  have cw := m (cf W).2.2.1 (cf W).2.2.2 w
  rw [split_transfer β μ v zero]
  have s (c x : ℝ) : d*(c*x)/u = d*c/u*x := by ring
  rw [mul_add,mul_add,add_div,add_div,s (β*μ X),s (β*μ Y),s (β^2*μ W)]
  refine le_trans ?_ (derivative_sum_bound ht (by linarith) ha (nn a) (nn X) (nn Y) (nn W) (en a))
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add cx cy)) cw)

end Response.Regular
