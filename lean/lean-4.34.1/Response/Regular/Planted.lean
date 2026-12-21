module

public import Response.Regular.HeadTable
public import Response.Regular.Excess
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def pairPort (p : ℝ) (a : Labels C) := portMass p a.1 * portMass p a.2

omit [DecidableEq C] in
theorem pair_unit {p : ℝ} (hq : q p (Fintype.card C) ≠ 0) :
    (∑ a : Labels C, pairPort p a) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairPort, ← Finset.mul_sum, port_unit hq, mul_one]

theorem tensor_unit {p : ℝ} (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (a : Labels C) : (∑ b, tensor (q p (Fintype.card C)) p a b * pairPort p b) = 1 := by
  let z := q p (Fintype.card C)
  rw [Fintype.sum_prod_type]
  have eq (i j : Option C) : tensor z p a (i,j)*pairPort p (i,j) =
      (kernel z p a.1 i*portMass p i)*(kernel z p a.2 j*portMass p j) := by
    unfold tensor pairPort; ring
  change (∑ i, ∑ j, tensor z p a (i,j)*pairPort p (i,j)) = 1
  simp only [eq, ← Finset.mul_sum, z, kernel_unit hp hq,mul_one]

theorem planted_tensor {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0) (a b : Labels C) :
    headTable p d a.1 b.1 * headTable p d a.2 b.2 =
      tensor (q p (Fintype.card C)) p a b * (pairPort p a*pairPort p b) := by
  simp only [port_factor fp hz hp hq,tensor,pairPort]
  ring

omit [DecidableEq C] in
theorem port_pos {p : ℝ} (hp : 0 < p) (hl : p < 1) (small : Fintype.card C*p < 1)
    (a : Option C) : 0 < portMass p a := by
  have h : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have a₀ := sub_pos.mpr small
  have a₁ := sub_pos.mpr hl
  cases a <;> simp only [portMass,plantedLetter,rowScale] <;> positivity

/-- Specialize the finite weighted excess estimate to the product
port distribution induced by the planted law. -/
theorem planted_excess {p L T : ℝ} {r : Labels C → ℝ}
    (hp : 0 < p) (hl : p < 1) (small : Fintype.card C*p < 1)
    (hr : ∑ a, r a = 1)
    (rows : ∀ i, (∑ j, r (i,j)) = ∑ j, pairPort p (i,j))
    (cols : ∀ j, (∑ i, r (i,j)) = ∑ i, pairPort p (i,j))
    (pos : ∀ a, 0 ≤ r a)
    (hL : 2 ≤ L) (ht : 0 ≤ T)
    (base : ∀ i j : C, pairPort p (some i,some j) ≤ T)
    (gap : ∀ i j : C, L ≤ Real.log (T / pairPort p (some i,some j)))
    (cap : ∀ i j, r (some i,some j) ≤ L*T) :
    massForm (tensor (q p (Fintype.card C)) p) r - 1 ≤
      (q p (Fintype.card C)/(1-p)^2)^2 * (4*T * ∑ a, cost (r a) (pairPort p a)) := by
  have h : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have a := (sub_pos.mpr hl).ne'
  exact excess_le a h.le (by unfold q at h; linarith) hr (pair_unit h.ne')
    (tensor_unit a h.ne') rows cols pos
    (fun b => mul_pos (port_pos hp hl small b.1) (port_pos hp hl small b.2))
    hL ht base gap cap

end Response.Regular
