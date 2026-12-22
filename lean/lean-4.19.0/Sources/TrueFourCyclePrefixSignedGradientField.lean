module

public import TrueFourCyclePrefixSignedGradientCavity
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem prefixAdjacency_literal_weighted_gradient (G : Graph) {N : ℕ}
    (M : Fin N→Fin N→ℝ) {p q δ ε X H r : ℝ}
    (hp : 0≤p) (hp1 : p≤1) (hq : 0≤q)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hε : 0≤ε)
    (hX : 1≤X) (hH : 1≤H) (hH2 : H^2 = (N:ℝ)*p^2) (hXH : X*H=(N:ℝ)*p)
    (hr : 0≤r) (hrH : r*H≤1)
    (hM0 : ∀ a b, 0≤M a b) (hM : ∀ a b, |M a b-prefixAdjacency G a b|≤δ*prefixAdjacency G a b)
    (hqShift : |q-p|≤δ*p)
    (hRowT : ∀ u : Fin N, (∑ x, prefixAdjacency G u x)≤2*(N:ℝ)*p)
    (hCodeT : ∀ u v : Fin N, u≠v → signedSquare (prefixAdjacency G) u v≤2*(N:ℝ)*p^2)
    (hCent : ∀ u v : Fin N, u≠v →
      |signedSquare (signedCenter (prefixAdjacency G) p) u v| ≤ 3*ε*H^2+2*p)
    (u v : Fin N) :
    |signedGradient (signedCenter (fun a b=>r*M a b) (r*q)) u v| ≤
      12^4*X*(3*ε+28*δ+(14+2*p)/H^2) := by
  let W := signedCenter M q
  let A : Fin N→Fin N→ℝ := prefixAdjacency G
  have hA0 (a b : Fin N) : 0≤A a b := by unfold A prefixAdjacency; split <;> norm_num
  have hA1 (a b : Fin N) : A a b≤1 := by unfold A prefixAdjacency; split <;> norm_num
  have hMu (a b : Fin N) : M a b≤2*A a b := by
    have h := (abs_le.mp (hM a b)).2
    change M a b-A a b≤δ*A a b at h
    linarith only [h,mul_le_of_le_one_left (hA0 a b) hδ1]
  have hqu : q≤2*p := by
    linarith only [(abs_le.mp hqShift).2,mul_le_of_le_one_left hp hδ1]
  have hD (a : Fin N) : M a a=0 := by
    refine (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
    simpa [prefixAdjacency] using hM a a
  have hZero (a : Fin N) : W a a=0 := by simp [W,signedCenter,hD]
  have hEntry (a b : Fin N) : |W a b|≤2 := by
    by_cases h : a=b
    · subst b
      rw [hZero,abs_zero]
      norm_num
    · change |M a b-(q-if a=b then q else 0)|≤2
      rw [ite_eq_right h,sub_zero]
      exact abs_le.mpr ⟨by linarith only [hM0 a b,hqu,hp1],
        by linarith only [hMu a b,hA1 a b,hq]⟩
  have hRow (a : Fin N) : (∑ b, |W a b|)≤12*X*H/2 := by
    calc
      _ ≤ ∑ b, (2*A a b+2*p) := by
        apply sum_le_sum
        intro b _
        by_cases h : a=b
        · subst b
          rw [hZero,abs_zero]
          exact add_nonneg (mul_nonneg (by norm_num) (hA0 _ _)) (mul_nonneg (by norm_num) hp)
        · change |M a b-(q-if a=b then q else 0)|≤_
          rw [ite_eq_right h,sub_zero]
          exact (abs_sub _ _).trans (add_le_add (by simpa [abs_of_nonneg (hM0 a b)] using hMu a b) (by simpa [abs_of_nonneg hq] using hqu))
      _ ≤ _ := by
        rw [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hT := hRowT a
        change (∑ x, A a x)≤2*(N:ℝ)*p at hT
        nlinarith only [hT,hXH]
  have hW (a b : Fin N) : |W a b-signedCenter A p a b|≤δ*(A a b+p) := by
    by_cases h : a=b
    · subst b
      rw [hZero]
      simp [signedCenter,A,prefixAdjacency,mul_nonneg hδ hp]
    · have H : W a b-signedCenter A p a b=(M a b-A a b)-(q-p) := by
        simp only [W,signedCenter,ite_eq_right h,sub_zero]
        ring
      rw [H]
      exact (abs_sub _ _).trans ((add_le_add (hM a b) hqShift).trans_eq (by ring))
  have hEq : (fun a b=>r*W a b) = signedCenter (fun a b=>r*M a b) (r*q) := by
    funext a b
    by_cases h : a=b <;> simp [W,signedCenter,h,mul_sub]
  rw [←hEq]
  exact prefixAdjacency_weighted_gradient G W hp hδ hδ1 hε (show (1:ℝ)≤12 by norm_num)
    hX hH hH2 hr (hrH.trans (by norm_num)) hZero hEntry hRow hW hRowT hCodeT hCent u v

#print axioms prefixAdjacency_literal_weighted_gradient
end
end JSP960.TrueFourCycle
