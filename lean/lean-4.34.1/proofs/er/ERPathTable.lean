module

public import ERPathPoisson
@[expose] public section

/-! A finite incidence table suffices. One column records the
history of the continuing port; its marginals can be estimated
before conditioning on the history of the entering port. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe PortPool
open scoped Classical Topology

variable {d : ℝ} {k l : ℕ} {A J : Type} [Fintype A] [Fintype J]
    (hd : 0 < d) (π : Stars l A k)
    (rev : A → A) (send : A → Option (Fin k)) (side : A → J)

def unitAt (v u : J) : ℝ := if u = v then 1 else 0

omit [Fintype A] in
theorem pairAt_sum (a : A) (x y : Fin k) (f : J → ℝ)
    {n : ℕ} (w : Fin n → PortPool.Letter A k) (b : Fin n) :
    pairAt rev side a x y f w b =
      ∑ v, f v * pairAt rev side a x y (unitAt v) w b := by
  by_cases h : (w b).tag = rev a ∧ x ≠ y ∧ x ∈ remaining w ∧ y ∈ remaining w
  · simp only [pairAt,ite_eq_left h,through,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro c _
    by_cases hc : (w c).incoming = none <;> simp [hc,unitAt,mul_ite]
  simp [pairAt,h]

theorem pairRead_sum (a : A) (x y : Fin k) (f : J → ℝ) :
    pairRead hd π rev side a x y f =
      ∑ v, f v * pairRead hd π rev side a x y (unitAt v) := by
  unfold pairRead
  simp_rw [← palm_scale]
  rw [← palm_sum]
  apply congrArg (palm hd π)
  funext j w
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => pairAt_sum rev side a x y f w b

theorem columns_of_table {μ : J → ℝ} {left : A → ℝ} {C δ : ℝ}
    (T : J → ℝ) (N : J → J → ℝ) (tn : ∀ i, 0 ≤ T i) (nn : ∀ i j, 0 ≤ N i j)
    (tc : (∑ i, T i) ≤ C) (nc : ∀ j, (∑ i, N i j) ≤ δ * μ j)
    (te : ∀ a, emptyPort rev send a → terminalRead hd π rev a ≤ left a * T (side a))
    (ne : ∀ a, emptyPort rev send a → ∀ x y, x ≠ y → ∀ j,
      pairRead hd π rev side a x y (unitAt j) ≤ left a * N (side a) j) :
    ColumnBound hd π rev send side μ left C δ := by
  refine ⟨⟨T,tn,tc,te⟩,?_⟩
  intro f nf
  refine ⟨fun i => ∑ j, N i j * f j,
    fun i => sum_nonneg fun j _ => mul_nonneg (nn i j) (nf j),?_,?_⟩
  · rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (nc j) (nf j)
  intro a active x y diff
  rw [pairRead_sum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc,mul_comm (f j)]
  exact mul_le_mul_of_nonneg_right (ne a active x y diff j) (nf j)

#print axioms columns_of_table
end Response.ERLower.Macro
