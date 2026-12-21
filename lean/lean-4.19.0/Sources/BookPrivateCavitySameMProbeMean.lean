module

public import BookPrivateCavitySameMProbeRootPairs
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

noncomputable def finiteExpectation (mass : Ω→ℝ) (f : Ω→ℝ) : ℝ := ∑ w,mass w*f w

theorem empiricalProbeMean_square (mass : Ω→ℝ) (Z : I→Ω→ℝ) (σ κ : ℝ)
    (hdiag : ∀ i,finiteExpectation mass (fun w => (Z i w)^2) ≤ σ)
    (hcross : ∀ i j,i≠j → finiteExpectation mass (fun w => Z i w*Z j w) ≤ κ)
    (hκ : 0≤κ) (hN : 0<Fintype.card I) :
    finiteExpectation mass (fun w => ((∑ i,Z i w)/(Fintype.card I:ℝ))^2)
      ≤ σ/(Fintype.card I : ℝ)+κ := by
  classical
  let n : ℝ := Fintype.card I
  have hn : 0<n := by
    dsimp [n]
    exact_mod_cast hN
  have hform :
      finiteExpectation mass (fun w => ((∑ i,Z i w)/n)^2) =
      (∑ i,∑ j,finiteExpectation mass (fun w => Z i w*Z j w))/n^2 := by
    unfold finiteExpectation
    simp_rw [div_pow,←mul_div_assoc,←Finset.sum_div,pow_two (∑ i,Z i _),Finset.sum_mul,
      Finset.mul_sum]
    simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun w i => ∑ j, mass w*(Z i w*Z j w))]
    simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun w j => mass w*(Z _ w*Z j w))]
  have hterm (i j : I) : finiteExpectation mass (fun w => Z i w*Z j w) ≤
      (if i=j then σ else 0)+κ := by
    by_cases hi : i=j
    · subst j
      have h := hdiag i
      simpa [pow_two] using h.trans (le_add_of_nonneg_right hκ)
    · simpa [hi] using hcross i j hi
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hterm i j))
  simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
  have hsum' : (∑ i,∑ j,finiteExpectation mass (fun w => Z i w*Z j w)) ≤ n*(σ+n*κ) := by
    dsimp [n]
    nlinarith only [hsum]
  change finiteExpectation mass (fun w => ((∑ i,Z i w)/n)^2) ≤ σ/n+κ
  rw [hform]
  calc
    _ ≤ (n*(σ+n*κ))/n^2 := div_le_div_of_nonneg_right hsum' (sq_nonneg n)
    _ = _ := by field_simp [hn.ne']; ring

theorem empiricalProbeMean_tail (mass : Ω→ℝ) (Z : I→Ω→ℝ) (σ κ r : ℝ)
    (hm : ∀ w,0≤mass w) (hr : 0<r)
    (hdiag : ∀ i,finiteExpectation mass (fun w => (Z i w)^2) ≤ σ)
    (hcross : ∀ i j,i≠j → finiteExpectation mass (fun w => Z i w*Z j w) ≤ κ)
    (hκ : 0≤κ) (hN : 0<Fintype.card I) :
    (∑ w, if r≤|(∑ i,Z i w)/(Fintype.card I : ℝ)| then mass w else 0)
      ≤ (σ/(Fintype.card I : ℝ)+κ)/r^2 := by
  have h : 0<r^2 := sq_pos_of_pos hr
  apply (le_div_iff₀ h).mpr
  rw [Finset.sum_mul]
  apply le_trans _ (empiricalProbeMean_square mass Z σ κ hdiag hcross hκ hN)
  unfold finiteExpectation
  refine Finset.sum_le_sum fun w _ => ?_
  let u : ℝ := (∑ i,Z i w)/(Fintype.card I:ℝ)
  change ((if r≤|u| then mass w else 0)*r^2) ≤ mass w*u^2
  split
  · rename_i hu
    have hu' : r^2 ≤ u^2 := by
      rw [←sq_abs u]
      exact pow_le_pow_left₀ hr.le hu 2
    exact mul_le_mul_of_nonneg_left hu' (hm w)
  · simp only [zero_mul]
    exact mul_nonneg (hm w) (sq_nonneg _)

end JSP960.BookPrivateCavity.SameM
