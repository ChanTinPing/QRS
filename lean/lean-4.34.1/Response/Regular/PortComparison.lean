module

public import Response.Regular.CoupledDivergence
public import Response.Regular.AbsorptionLimit
public import Response.Regular.CellBounds
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

/-- The first estimate of Warning II (3) for every admissible coupling
of two actual valid stars. Here d counts sites other than a selected port. -/
def PortComparison (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    let K := tensor (C:=C) (q p (Fintype.card C)) p
    let r := fun a => ∑ b, H a b
    let μ₀ := fiber (centres (C:=C) (d:=d)) (pairedLaw p)
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (K a b*(pairPort p a*pairPort p b)) →
    (∑ a, cost (r a) (pairPort p a)) ≤
      544*(∑ a, cost (fiber centres ν a) (μ₀ a)) +
      15000000*(∑ a, ∑ b, (√(H a b)-√(K a b*(r a*r b)))^2)

theorem derive_comparison {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p : ℝ} (hk : 0 < (k:ℝ)) (large : 4 ≤ log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (ht : 3*p ≤ 1)
    (bl : Balanced k (d+1) p) (lf : exp (-(6*log k)) ≤ (q p k)^2*(minimumMass k)^2)
    (th : sizeCost k (d+1) p/2*(520*(q p k/(1-p)^2)^2) ≤ 1/2)
    (est : sizeCost k (d+1) p*(260*(6*log k)) ≤ 15000000) :
    PortComparison C d p := by
  subst k
  intro ν H law pos c K r μ₀ feasible
  have lt : p < 1 := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have pair := paired_balance hk bl z
  have ref := coupled_divergence ν H law pos c fp hz hp small ht
    (show 2 ≤ log (Fintype.card C)/2 by linarith)
    (show 1 ≤ 6*log (Fintype.card C) by linarith)
    (show 0 < minimumMass (Fintype.card C) by unfold minimumMass; positivity)
    (fun a => (pair a).1) lf
    (fun a => (signal_weight z a).trans_le (single_balance hk bl a).2.2.1)
    (fun a => (pair a).2.1) (fun a => (pair a).2.2)
    (by unfold sizeCost scaledSize at th; linarith only [th]) feasible
  exact ref.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right est
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)))

end Response.Regular
