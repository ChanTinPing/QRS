module

public import Response.Regular.EnergyAbs
public import Response.Regular.CellGap
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C]

def hardSquare (r μ : Labels C → ℝ) : ℝ :=
  ∑ b : C, ∑ a : C, (r (some a,some b) - μ (some a,some b))^2

theorem hard_square_cost {r μ : Labels C → ℝ} {k η : ℝ}
    (hk : 0 < k) (l : 4 ≤ log k) (e : 0 < η)
    (h : log k ^ 2 / k ≤ η^2)
    (pos : ∀ a, 0 ≤ r a) (ref : ∀ a, 0 < μ a)
    (b : ∀ a, μ a ≤ 4/k^2)
    (cap : ∀ i j, r (some i,some j) ≤ 2*η/k) :
    hardSquare r μ ≤ 4*cellScale k η * ∑ a, cost (r a) (μ a) := by
  have u : 0 < log k := by linarith
  have ht : 0 ≤ cellScale k η := by unfold cellScale; positivity
  have nn (a : Labels C) := cost_nonneg (pos a) (ref a)
  unfold hardSquare
  rw [Finset.sum_comm,Fintype.sum_prod_type,Fintype.sum_option]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => nn (none,j))) (by positivity : 0 ≤ 4*cellScale k η))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_option]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn (some i,none)))
    (by positivity : 0 ≤ 4*cellScale k η))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨a,c⟩ := cell_gap hk l e h (ref (some i,some j)) (b _)
  exact cost_bound (pos _) (ref _) a (by linarith) c (by rw [cell_cap hk u]; exact cap i j)

theorem square_cost {r μ : Labels C → ℝ} {k : ℝ}
    (hk : 0 < k) (l : 4 ≤ log k) (h : log k ^ 2 / k ≤ 1^2)
    (pos : ∀ a, 0 ≤ r a) (ref : ∀ a, 0 < μ a)
    (b : ∀ a, μ a ≤ 4/k^2) (cap : ∀ a, r a ≤ 2/k) :
    (∑ a, (r a - μ a)^2) ≤ 4*cellScale k 1 * ∑ a, cost (r a) (μ a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨s,g⟩ := cell_gap hk l (by norm_num : (0:ℝ)<1) h (ref a) (b a)
  exact cost_bound (pos a) (ref a) s (by linarith) g
    (by rw [cell_cap hk (by linarith),mul_one]; exact cap a)

variable [DecidableEq C]

theorem hard_excess {r : Labels C → ℝ} {p : ℝ}
    (hp : 0 < p) (hl : p < 1) (small : Fintype.card C*p < 1)
    (hr : ∑ a, r a = 1)
    (rows : ∀ i, (∑ j, r (i,j)) = portMass p i)
    (cols : ∀ j, (∑ i, r (i,j)) = portMass p j) :
    |massForm (tensor (q p (Fintype.card C)) p) r - 1| ≤
      (q p (Fintype.card C)/(1-p)^2)^2 * hardSquare r (pairPort p) := by
  have h : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have a := (sub_pos.mpr hl).ne'
  rw [linear_cancel (tensor_sym _ _) hr (pair_unit h.ne') (tensor_unit a h.ne'),mass_energy]
  refine energy_abs ?_ ?_ a h.le (by nlinarith)
  · intro i
    simp only [Finset.sum_sub_distrib,rows,pairPort,← Finset.mul_sum,port_unit h.ne',
      mul_one,sub_self]
  · intro j
    simp only [Finset.sum_sub_distrib,cols,pairPort,← Finset.sum_mul,port_unit h.ne',
      one_mul,sub_self]

end Response.Regular
