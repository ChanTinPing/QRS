module

public import TrueFourCyclePrefixSignedGradientPhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem prefixAdjacency_perturbed_square (G : Graph) {N : ℕ} (W : Fin N→Fin N→ℝ)
    {p δ d q : ℝ} (hp : 0≤p) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hW : ∀ u v, |W u v-signedCenter (prefixAdjacency G) p u v|≤δ*(prefixAdjacency G u v+p))
    {u v : Fin N}
    (hQuv : signedSquare (prefixAdjacency G) u v≤q)
    (hRu : (∑ x, prefixAdjacency G u x)≤d)
    (hRv : (∑ x, prefixAdjacency G x v)≤d) :
    |signedSquare W u v-signedSquare (signedCenter (prefixAdjacency G) p) u v| ≤
      4*δ*(q+2*p*d+(N:ℝ)*p^2) := by
  let A : Fin N→Fin N→ℝ := prefixAdjacency G
  let E : Fin N→Fin N→ℝ := fun x y=>A x y+p
  have hA (a b : Fin N) : 0≤A a b := by unfold A prefixAdjacency; split <;> norm_num
  have hE (a b : Fin N) : 0≤E a b := add_nonneg (hA _ _) hp
  have hCenter (a b : Fin N) : |signedCenter A p a b| ≤ E a b := by
    by_cases h : a=b
    · simpa [signedCenter,h,abs_of_nonneg (hA _ _),E] using (le_add_of_nonneg_right hp : A a b≤A a b+p)
    · simpa [signedCenter,h,abs_of_nonneg (hA _ _),abs_of_nonneg hp,E] using abs_sub (A a b) p
  have hWB (a b : Fin N) : |W a b| ≤ 2*E a b := by
    have H := abs_sub_le (W a b) (signedCenter A p a b) 0
    simp only [sub_zero] at H
    exact H.trans (by
      have t₁ := (hW a b).trans (mul_le_of_le_one_left (hE _ _) hδ1)
      change |W a b - signedCenter A p a b| ≤ E a b at t₁
      linarith only [t₁,hCenter a b])
  have hEnv : ∑ x, E u x * E x v ≤ q+2*p*d+(N:ℝ)*p^2 := by
    dsimp [E]
    have hs (x : Fin N) : (A u x+p)*(A x v+p)=
        A u x*A x v+p*A u x+p*A x v+p^2 := by ring
    simp_rw [hs,Finset.sum_add_distrib,←Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    have h0 : (∑ x, A u x*A x v) ≤ q := hQuv
    have h1 := mul_le_mul_of_nonneg_left hRu hp
    have h2 := mul_le_mul_of_nonneg_left hRv hp
    linarith only [h0,h1,h2]
  have hh := signedSquare_perturbation W (signedCenter A p) E u v hδ (show (0:ℝ)≤2 by norm_num)
    hE hWB (fun a b => (hCenter a b).trans (by linarith [hE a b])) hW hEnv
  exact hh.trans_eq (by ring)

#print axioms prefixAdjacency_perturbed_square
end
end JSP960.TrueFourCycle
