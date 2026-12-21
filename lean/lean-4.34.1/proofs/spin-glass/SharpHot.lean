module

public import SharpHotGraph
public import ChainHigh
@[expose] public section

/-!
# Uniform high-temperature test for a chain

Each of the two oriented distances from a fixed site is injective.
A free or periodic distance is one of these two. This avoids counting
the two orientations of an edge twice.
-/

namespace SharpHot
open SpinChain SpinChain.Hot
noncomputable section

variable {L : ℕ} {σ : ℝ}

def rowBound (β σ : ℝ) := 2 * β^2 * ∑' n, decay σ n

theorem row (periodic : Bool) (β : ℝ) (hs : 1/2 < σ) (x : Fin L) :
    ∑ j, weight (amplitude periodic β σ) x j ≤ rowBound β σ := by
  let d (i : Fin L) := if x < i then i.val - x.val else L - (x.val - i.val)
  have hd : Set.InjOn d (↑(Finset.univ : Finset (Fin L))) := by
    intro i _ j _ h
    unfold d at h
    split_ifs at h <;> omega
  have he : Set.InjOn (fun i => L - d i) (↑(Finset.univ : Finset (Fin L))) := by
    intro i h j k hk
    refine hd h k ?_
    change L - d i = L - d j at hk
    unfold d at hk ⊢
    split_ifs at hk ⊢ <;> omega
  have ht (i : Fin L) (k : ℕ) (hk : k = d i ∨ k = L-d i) :
      β^2 * decay σ k ≤ β^2 * (decay σ (d i) + decay σ (L-d i)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases hk with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ ∑ i, β^2 * (decay σ (d i) + decay σ (L-d i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rcases lt_trichotomy x i with h | h | h
      · simp only [weight, amplitude, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_pow, zero_pow
          (by decide : 2 ≠ 0), add_zero]
        apply ht i (SpinChain.dist periodic (x,i))
        simp only [SpinChain.dist, d, ite_eq_left h]
        split <;> omega
      · subst i
        simp only [weight, amplitude, lt_self_iff_false, ite_false, zero_pow (by decide : 2 ≠ 0),
          zero_add]
        exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · simp only [weight, amplitude, ite_eq_left h, ite_eq_right (not_lt.mpr h.le), mul_pow, zero_pow
          (by decide : 2 ≠ 0), zero_add]
        apply ht i (SpinChain.dist periodic (i,x))
        simp only [SpinChain.dist, d, ite_eq_right (not_lt.mpr h.le)]
        split <;> omega
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, rowBound, mul_comm 2, mul_assoc, two_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (decay_subsum hs Finset.univ d hd)
          (decay_subsum hs Finset.univ (fun i => L-d i) he)) (sq_nonneg _)

theorem chain {β : ℝ} (hs : 1/2 < σ) (hη : rowBound β σ < 1/4) (hL : 0 < L)
    (periodic : Bool) :
    expect periodic β σ (fun _ : Spin L => 1) (fun z => overlap z ^ 2) ≤
      (1-2*rowBound β σ)/((1-4*rowBound β σ)*L) :=
  graph _ hL hη (row periodic β hs)

theorem chain_susceptibility {β : ℝ} (hs : 1/2 < σ) (hη : rowBound β σ < 1/4)
    (periodic : Bool) (y : Fin L) :
    ∑ i, square (amplitude periodic β σ) i y ≤
      (1-2*rowBound β σ)/(1-4*rowBound β σ) :=
  susceptibility _ y hη (row periodic β hs)

end
end SharpHot
