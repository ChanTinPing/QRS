module

public import ERWarningDrop
public import Response.ER.Variation
@[expose] public section

/-! The two selected incoming blanks pay their scalar masses. Removing
both sockets from the normalizing denominator costs at most four. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

include hk in
theorem socket_factor (u : Inputs (n+1)) (b : Fin (n+1)) :
    ER.Z k (inputs u) = ER.Z k (inputs (tail b u)) *
      ER.q k (message hk (tail b u)).val (u b).val := by
  have eq : b.insertNth (α:=fun _ => UnitInterval) (u b) (tail b u) = u := by
    funext j
    by_cases h : j = b
    · simp [h]
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq h
    simp [tail]
  have drop := z_insert hk b (u b) (tail b u)
  rw [eq] at drop
  exact drop.trans (factor hk _ (inputs_mem _) _)

include hk in
theorem q_range (x y : UnitInterval) : 1/2 ≤ ER.q k x y ∧ ER.q k x y ≤ 1 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have p : (0:ℝ) < k := by linarith
  have b : (1-x.val)*(1-y.val) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr y.property.2)
      (sub_le_self _ x.property.1)).trans (sub_le_self _ y.property.1)
  unfold ER.q
  exact ⟨by linarith only [(div_le_iff₀ p).mpr (show (1-x.val)*(1-y.val) ≤ 1/2*k by linarith)],
    sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr x.property.2)
      (sub_nonneg.mpr y.property.2)) p.le)⟩

include hk in
theorem z_tail (u : Inputs (n+1)) (b : Fin (n+1)) :
    ER.Z k (inputs (tail b u)) ≤ 2 * ER.Z k (inputs u) := by
  rw [socket_factor hk u b]
  linarith only [mul_le_mul_of_nonneg_left
    (q_range hk (message hk (tail b u)) (u b)).1 (z_pos hk (tail b u)).le]

theorem twoBlank_bound (u : Inputs (n+2)) (b : Fin (n+2)) (c : Fin (n+1))
    (x y : Fin k) (ne : x ≠ y) :
    twoBlank hk u b c x y ≤
      4*(u b).val*(u (b.succAbove c)).val *
        (avoiding k 2 (inputs (tail c (tail b u))) / ER.Z k (inputs (tail c (tail b u)))) := by
  let t := tail c (tail b u)
  have hz : ER.Z k (inputs t) ≤ 4 * ER.Z k (inputs u) := by
    unfold t
    linarith only [z_tail hk u b,z_tail hk (tail b u) c]
  rw [twoBlank_eq hk u b c x y ne,← mul_div_assoc,div_le_div_iff₀ (z_pos hk u) (z_pos hk t)]
  have nn := mul_nonneg (u b).property.1 (mul_nonneg (u (b.succAbove c)).property.1
    (avoiding_bounds hk _ (inputs_mem t)).2.1)
  refine (mul_le_mul_of_nonneg_left hz nn).trans_eq ?_
  unfold t
  ring

#print axioms twoBlank_bound
end Response.ERLower.WordKernel
