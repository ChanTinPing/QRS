module

public import CriticalQueryPredictableRareStop
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

/-!
# Adaptive unseen-root domination of the whole marked family ledger
At each new root the spatial label may depend on previous families. A
bounded one-root density ratio still multiplies along the true adaptive
history. The same conditional branching array given that root incurs no
extra factor. This does not condition on future successful roots.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem joint_root_domination (p q : FiniteLaw X) (K : X → FiniteLaw Y) (a : ℝ)
    (h : ∀ x, p.mass x ≤ a*q.mass x) (z : X×Y) :
    (join p K).mass z ≤ a*(join q K).mass z := by
  have hz := mul_le_mul_of_nonneg_right (h z.1) ((K z.1).nonneg z.2)
  simpa only [join,mul_assoc] using hz

theorem adaptive_path_domination (K L : List X → FiniteLaw X) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ hs x, (K hs).mass x ≤ a*(L hs).mass x)
    (n : ℕ) (hs : List X) (w : Path X n) :
    (pathLaw K hs n).mass w ≤ a^n*(pathLaw L hs n).mass w := by
  induction n generalizing hs with
  | zero => simp [pathLaw,nilLaw]
  | succ n ih =>
    change (K hs).mass w.1*(pathLaw K (w.1::hs) n).mass w.2 ≤
      a^(n+1)*((L hs).mass w.1*(pathLaw L (w.1::hs) n).mass w.2)
    have hm := mul_le_mul (h hs w.1) (ih (w.1::hs) w.2)
      ((pathLaw K (w.1::hs) n).nonneg w.2)
      (mul_nonneg ha ((L hs).nonneg w.1))
    exact hm.trans_eq (by rw [pow_succ]; ring)

theorem nonnegative_adaptive_family_sum (K L : List X → FiniteLaw X) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ hs x, (K hs).mass x ≤ a*(L hs).mass x)
    (n : ℕ) (hs : List X) (f : Path X n → ℝ) (hf : ∀ w, 0 ≤ f w) :
    pathMean (pathLaw K hs n) f ≤ a^n*pathMean (pathLaw L hs n) f := by
  unfold pathMean
  rw [mul_sum]
  exact sum_le_sum (fun w _ => (mul_le_mul_of_nonneg_right
    (adaptive_path_domination K L a ha h n hs w) (hf w)).trans_eq (by ring))

/-- Actual unrestricted/unseen uniform root atom ratio. Given a fresh root
chosen uniformly from S, a shared conditional family kernel can then use
joint_root_domination directly. -/
theorem uniform_unseen_ratio [DecidableEq X] (S : Finset X) (hS : S.Nonempty) (x : X) :
    (if x∈S then (1:ℝ)/S.card else 0) ≤
      ((Fintype.card X : ℝ)/S.card)*(1/(Fintype.card X : ℝ)) := by
  have hN : 0 < (Fintype.card X : ℝ) := by
    have hh := (card_le_univ S)
    have hs := card_pos.mpr hS
    exact_mod_cast hs.trans_le hh
  have he : ((Fintype.card X : ℝ)/S.card)*(1/(Fintype.card X : ℝ)) = 1/S.card := by
    field_simp [hN.ne']

  rw [he]
  by_cases hx : x∈S <;> simp [hx]

/-- If at most Q of N host labels are known, the product of J root density
losses is at most exp(2JQ/N), bounded at critical J=O(R), Q=O(N/R). -/
theorem aggregate_root_density_bound (N Q : ℝ) (J : ℕ)
    (hN : 0 < N) (hQ : 0 ≤ Q) (hhalf : Q ≤ N/2) :
    (N/(N-Q))^J ≤ Real.exp (2*J*Q/N) := by
  have hD : 0 < N-Q := by linarith
  have he : N/(N-Q) = 1+Q/(N-Q) := by
    field_simp [hD.ne']
    ring
  have h1 : Q/(N-Q) ≤ 2*Q/N := by
    apply (div_le_iff₀ hD).mpr
    have hX : 0 ≤ 2*Q/N := by positivity
    have hh := mul_le_mul_of_nonneg_left (show N/2 ≤ N-Q by linarith) hX
    have hz : (2*Q/N)*(N/2) = Q := by field_simp [hN.ne']
    rwa [hz] at hh
  have h2 : N/(N-Q) ≤ Real.exp (2*Q/N) := by
    rw [he]
    exact (by linarith : 1+Q/(N-Q) ≤ 1+2*Q/N).trans
      (by simpa only [add_comm] using Real.add_one_le_exp (2*Q/N))
  apply (pow_le_pow_left₀ (div_nonneg hN.le hD.le) h2 J).trans
  rw [← Real.exp_natCast_mul]
  apply le_of_eq
  congr 1
  ring

#print axioms adaptive_path_domination
#print axioms nonnegative_adaptive_family_sum
#print axioms aggregate_root_density_bound
end
end JSP960.CriticalQuery.Predictable

