module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPowerRowDeviation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

private theorem off_long_root_pow_exp_one (δ : ℝ) (hδ : 0≤δ) (k : ℕ)
    (hk : (k:ℝ)*δ≤1) : (1+δ)^k≤Real.exp 1 := by
  calc
    _ ≤ (Real.exp δ)^k := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp δ) k
    _ = Real.exp ((k:ℝ)*δ) := by rw [Real.exp_natCast_mul]
    _ ≤ _ := Real.exp_le_exp.mpr hk

/-- One same-host sharp return theorem: the projective residual
pays linearly in row error only at the fixed resolving depth K;
positive propagation afterward costs only m times the row error. -/
theorem off_long_root_sharp_return
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (P : Matrix I I ℝ) (δ err : ℝ) (hδ : 0≤δ) (hδ₁ : δ≤1) (_hErr : 0≤err)
    (hP : ∀ i j,0≤P i j) (hSym : P.transpose=P)
    (hRow : ∀ i,|(∑ j,P i j)-1|≤δ)
    (K m : ℕ) (hK : 0<K) (hKm : K≤ m)
    (hSmall : (m:ℝ)*δ≤1)
    (hResidual : ∀ i j : I,|((P-flatLinkMatrix (I:=I))^K) i j|≤err)
    (i j : I) :
    let d := (Fintype.card I:ℝ)
    let C := (K:ℝ)*Real.exp 1+3^K
    |d*(P^m) i j-1|≤
      (d*err+C*δ+(K:ℝ)*(Real.exp 1*(C*δ)))*
        (1+((m-K:ℕ):ℝ)*δ*Real.exp 1)+((m-K:ℕ):ℝ)*δ*Real.exp 1 := by
  intro d C
  let F : Matrix I I ℝ := flatLinkMatrix
  let E := P-F
  have hd : 0<d := by unfold d; exact_mod_cast (Fintype.card_pos (α:=I))
  have hC : 0≤C := by unfold C; positivity
  have hColP (j : I) : |(∑ i,P i j)-1|≤δ := by
    have hEq : (∑ i,P i j)=∑ i,P j i := by
      apply sum_congr rfl
      intro i _
      exact congrFun (congrFun hSym j) i
    rw [hEq]
    exact hRow j
  have hSumE (j : I) : |∑ i,E i j|≤δ := by
    simp only [E,Matrix.sub_apply,Finset.sum_sub_distrib]
    have hF : (∑ i,F i j)=1 := by
      unfold F flatLinkMatrix
      rw [Finset.sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ hd.ne']
    rw [hF]
    exact hColP j
  have hAbsE (j : I) : (∑ i,|E i j|)≤3 := by
    have h : (∑ i,|E i j|)≤∑ i,(P i j+F i j) := by
      apply sum_le_sum
      intro i _
      simp only [E,Matrix.sub_apply]
      rw [sub_eq_add_neg (P i j)]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_neg,abs_of_nonneg (hP i j),abs_of_nonneg (show 0≤F i j by unfold F flatLinkMatrix; positivity)])
    refine h.trans ?_
    rw [Finset.sum_add_distrib]
    have hF : (∑ i,F i j)=1 := by
      unfold F flatLinkMatrix
      rw [Finset.sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ hd.ne']
    rw [hF]
    linarith only [(abs_le.mp (hColP j)).2,hδ₁]
  have hPow (k : ℕ) (hk : k≤ m) : (1+δ)^k≤Real.exp 1 :=
    off_long_root_pow_exp_one δ hδ k
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ).trans hSmall)
  have hBase (u v : I) :
      |d*(P^K) u v-1|≤d*err+C*δ+(K:ℝ)*(Real.exp 1*(C*δ)) := by
    apply off_long_root_first_mixed_entry P E d δ (Real.exp 1) C err hd (by positivity) hδ hC K hK u v
    · exact sub_sub_cancel P F
    · refine (off_long_root_link_pow_row_error P hP δ hδ hδ₁ hRow _ u).trans ?_
      have hK' : (K-1:ℕ)≤K := by omega
      have hP' := hPow (K-1) (hK'.trans hKm)
      have hB' : ((K-1:ℕ):ℝ)*δ*(1+δ)^(K-1)≤(K:ℝ)*δ*Real.exp 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hK') hδ) hP' (by positivity) (by positivity)
      refine hB'.trans ?_
      unfold C
      nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤3) K) hδ]
    · intro k hk
      rw [abs_of_nonneg (Finset.sum_nonneg (fun v _=>off_long_root_link_pow_nonneg P hP k u v))]
      exact (off_long_root_link_pow_rows P hP δ hδ hδ₁ hRow k u).2.trans
        (hPow k (hk.le.trans hKm))
    · intro k hk hk₀
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
      refine (off_long_root_residual_pow_column_error E 3 δ (by norm_num) hδ hAbsE hSumE l v).trans ?_
      apply mul_le_mul_of_nonneg_right _ hδ
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (by omega : l≤K)).trans
        (le_add_of_nonneg_left (by positivity))
    · exact hResidual u v
  have hRow' (x : I) : |(∑ y,(P^(m-K)) x y)-1|≤((m-K:ℕ):ℝ)*δ*Real.exp 1 :=
    (off_long_root_link_pow_row_error P hP δ hδ hδ₁ hRow _ x).trans
      (mul_le_mul_of_nonneg_left (hPow _ (by omega)) (by positivity))
  rw [show P^m=P^(m-K)*P^K by rw [←pow_add,Nat.sub_add_cancel hKm]]
  exact off_long_root_relative_extend _ _ d _ _ (by positivity)
    (off_long_root_link_pow_nonneg P hP _) hRow' hBase i j

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
