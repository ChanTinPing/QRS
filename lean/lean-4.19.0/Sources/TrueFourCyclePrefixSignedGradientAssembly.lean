module

public import TrueFourCyclePrefixSignedGradientWeighted
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem prefixAdjacency_weighted_gradient (G : Graph) {N : ℕ}
    (W : Fin N→Fin N→ℝ) {p δ ε C X H r : ℝ}
    (hp : 0≤p) (hδ : 0≤δ) (hδ1 : δ≤1) (hε : 0≤ε)
    (hC : 1≤C) (hX : 1≤X) (hH : 1≤H) (hH2 : H^2 = (N:ℝ)*p^2)
    (hr : 0≤r) (hrC : r*H≤C)
    (hZero : ∀ a, W a a=0) (hWE : ∀ a b, |W a b|≤2)
    (hNormRow : ∀ u, (∑ x, |W u x|)≤C*X*H/2)
    (hW : ∀ u v, |W u v-signedCenter (prefixAdjacency G) p u v|≤δ*(prefixAdjacency G u v+p))
    (hRowT : ∀ u : Fin N, (∑ x, prefixAdjacency G u x)≤2*(N:ℝ)*p)
    (hCodeT : ∀ u v : Fin N, u≠v → signedSquare (prefixAdjacency G) u v≤2*(N:ℝ)*p^2)
    (hCent : ∀ u v : Fin N, u≠v →
      |signedSquare (signedCenter (prefixAdjacency G) p) u v| ≤ 3*ε*H^2+2*p)
    (u v : Fin N) :
    |signedGradient (fun a b=>r*W a b) u v| ≤
      C^4*X*(3*ε+28*δ+(14+2*p)/H^2) := by
  let ζ := 3*ε+28*δ+2*p/H^2
  have hζ : 0≤ζ := by dsimp [ζ]; positivity
  have hHX : 0≤C*X*H := by positivity
  have hSq (a : Fin N) : |signedSquare W a a| ≤ C*X*H := by
    unfold signedSquare
    calc
      _ ≤ ∑ b, |W a b * W b a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |W a b| * 2 := by
        apply sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hWE b a) (abs_nonneg _)
      _ ≤ _ := by rw [←sum_mul]; linarith only [hNormRow a]
  have hOff (a : Fin N) (hav : a≠v) : |signedSquare W a v|≤ζ*H^2 := by
    have hRv : (∑ x, prefixAdjacency G x v)≤2*(N:ℝ)*p := by
      simpa only [prefixAdjacency_symm G _ v] using hRowT v
    have hPt := prefixAdjacency_perturbed_square G W hp hδ hδ1 hW
      (hCodeT a v hav) (hRowT a) hRv
    have hP : |signedSquare W a v - signedSquare (signedCenter (prefixAdjacency G) p) a v|
        ≤ 28*δ*H^2 := by
      convert hPt using 1
      rw [hH2]
      ring
    have Ht := (abs_sub_le (signedSquare W a v)
      (signedSquare (signedCenter (prefixAdjacency G) p) a v) 0)
    simp only [sub_zero] at Ht
    apply Ht.trans
    have hEq : ζ*H^2 = 3*ε*H^2+28*δ*H^2+2*p := by
      dsimp [ζ]
      field_simp [show H≠0 by linarith]
      ring
    rw [hEq]
    linarith only [hP,hCent a v hav]
  have hBase := signedGradient_coarse_scale W u v hζ hC hX hH hr hrC hZero hWE
    ((hNormRow u).trans (by linarith only [hHX])) hSq hOff
  refine hBase.trans_eq ?_
  dsimp [ζ]
  ring

#print axioms prefixAdjacency_weighted_gradient
end
end JSP960.TrueFourCycle
