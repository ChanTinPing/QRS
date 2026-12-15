import RemovalTerminalLawEarlyTrackingBFLOuterDrift
import RemovalTerminalLawEarlyTrackingNormalizedTail

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem bounded_average_mgf_any_jump {I : Type*} (A : Finset I) (hA : A.Nonempty)
    (X : I → ℝ) (J : ℝ) (hJ : 0<J) (hX : ∀ u ∈ A, 0 ≤ X u ∧ X u ≤ J) (θ : ℝ) :
    let d := (∑ u ∈ A, X u)/(A.card:ℝ);
    (∑ u ∈ A, Real.exp (θ*(X u-d)))/(A.card:ℝ) ≤
      Real.exp (((Real.exp (θ*J)-1)/J-θ)*d) := by
  dsimp only
  let n := (A.card : ℝ)
  let d := (∑ u ∈ A, X u) / n
  let c := (Real.exp (θ * J) - 1) / J
  have hn : 0 < n := by
    change (0 : ℝ) < (A.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr hA
  change (∑ u ∈ A, Real.exp (θ * (X u - d))) / n ≤ Real.exp ((c-θ)*d)
  have he (u : I) (hu : u ∈ A) : Real.exp (θ * X u) ≤ 1 + c * X u := by
    obtain ⟨hx0,hx3⟩ := hX u hu
    have hf := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*J))
      (sub_nonneg.mpr ((div_le_iff₀ hJ).mpr (by simpa using hx3))) (div_nonneg hx0 hJ.le)
      (show (1-X u/J) + X u/J = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hf
    have ha : X u / J * (θ * J) = θ * X u := by field_simp [hJ.ne']; ring
    rw [ha] at hf
    exact hf.trans_eq (by dsimp [c]; ring)
  have hs := Finset.sum_le_sum (s := A) he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hs' : (∑ u ∈ A, Real.exp (θ * X u)) / n ≤ 1 + c * d := by
    apply (div_le_iff₀ hn).mpr
    have heq : (1+c*d)*n = n+c*(∑ u ∈ A, X u) := by
      dsimp only [d]
      rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    rw [heq]
    exact hs
  have hf :
      (∑ u ∈ A, Real.exp (θ * (X u - d))) / n =
        Real.exp (-θ*d) * ((∑ u ∈ A, Real.exp (θ * X u)) / n) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hf]
  apply (mul_le_mul_of_nonneg_left (hs'.trans (by simpa [add_comm] using Real.add_one_le_exp (c*d)))
    (Real.exp_nonneg _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

theorem bounded_average_mgf_small_jump {I : Type*} (A : Finset I) (hA : A.Nonempty)
    (X : I → ℝ) (J : ℝ) (hJ : 0<J) (hX : ∀ u∈A,0≤X u ∧ X u≤J)
    (v : ℝ) (hv : |v*J|≤1) :
    let d := (∑ u ∈ A,X u)/(A.card:ℝ)
    (∑ u ∈ A, Real.exp (v*(X u-d)))/(A.card:ℝ) ≤ Real.exp (J*v^2*d) := by
  dsimp only
  have H := bounded_average_mgf_any_jump A hA X J hJ hX v
  apply H.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Finset.sum_nonneg fun u hu => (hX u hu).1) (by positivity))
  have hv' : |v*J/3|≤1/3 := by
    rw [abs_div,abs_of_pos (show (0:ℝ)<3 by norm_num)]
    linarith
  have hψ := trackedPsi_le_square (v*J/3) hv'
  have C : 3/J*trackedPsi (v*J/3)=((Real.exp (v*J)-1)/J-v) := by
    unfold trackedPsi
    have he : 3*(v*J/3)=v*J := by ring
    have he' : (v*J/3)*3=v*J := by ring
    simp only [he,he']
    field_simp [hJ.ne']
    ring
  rw [←C]
  have H' := mul_le_mul_of_nonneg_left hψ (show 0≤3/J by positivity)
  exact H'.trans_eq (by field_simp [hJ.ne']; ring)

end JSP960.RemovalTerminalLaw
