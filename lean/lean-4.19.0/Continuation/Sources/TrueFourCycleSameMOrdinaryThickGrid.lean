module

public import TrueFourCycleSameMOrdinaryWindowActual
@[expose] public section

/-! Source-only quarter-cut bills. Keep the actual integer density grid,
the exact (n^{11/8},n^{5/4},n^{9/8}) powers, and any subpolynomial
or explicitly tiny positive loss separately. -/
namespace JSP960.TrueFourCycle
open Finset Real JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline
open scoped BigOperators
noncomputable section

theorem ordinary_quarter_density_floor {n : ℕ} (hn : 12≤n) :
    (n:ℝ)^(-(1/4:ℝ))≤sharedBFLp n (actualCut (1/4:ℝ) n) := by
  have H := (integer_cut_polynomial_corridor (show (0:ℝ)≤1/4 by norm_num)
    (show (1/4:ℝ)≤1/2 by norm_num) hn).1
  change (n:ℝ)^((1/4:ℝ)-1/2)≤sharedBFLp n (actualCut (1/4:ℝ) n) at H
  convert H using 2
  norm_num

theorem ordinary_quarter_integer_grid_powers {n : ℕ} (hn : 12≤n) :
    let A := actualCut (1/4:ℝ) n
    let p := sharedBFLp n
    (∑ i∈range A, (p i)^(-(2:ℝ)))≤(n:ℝ)^(9/4:ℝ) ∧
    (∑ i∈range A, (p i)^(-(7/2:ℝ)))≤(n:ℝ)^(21/8:ℝ) := by
  intro A p
  let N := (n:ℝ)
  let M := (n.choose 2:ℝ)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hM : 0<M := by change (0:ℝ)<(n.choose 2:ℝ); exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hM' : M≤N^2 := by
    unfold M N
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg hN.le (show (0:ℝ)≤(n:ℝ)+1 by linarith only [hN])]
  have hCut : A≤lowerCommonSteps n := ordinary_quarter_cut_le_shared n (by omega)
  have hp (i : ℕ) (hi : i≤A) : 0<p i := native_degree_grid_p_pos hn (hi.trans hCut)
  have hp0 : p 0=1 := by simp [p,sharedBFLp,bflNoiseDensity,M,hM.ne']
  have hpStep (i : ℕ) (_ : i<A) : p (i+1)=p i-3/M := by
    unfold p sharedBFLp bflNoiseDensity M
    push_cast
    rw [←sub_div]
    congr 1
    ring
  have hpA : N^(-(1/4:ℝ))≤p A := ordinary_quarter_density_floor hn
  have hAll (i : ℕ) (hi : i≤A) : N^(-(1/4:ℝ))≤p i := by
    refine hpA.trans ?_
    unfold p sharedBFLp bflNoiseDensity
    have hi' : (i:ℝ)≤A := by exact_mod_cast hi
    exact div_le_div_of_nonneg_right (by linarith only [hi']) hM.le
  have hInv : (p A)⁻¹≤N^(1/4:ℝ) :=
    (inv_anti₀ (Real.rpow_pos_of_pos hN _) hpA).trans_eq (by rw [←Real.rpow_neg hN.le]; congr 1; ring)
  have hSum := ordinary_reciprocal_affine_grid 1 (3/M) (by norm_num) (by positivity) A p hp hpStep
  simp only [one_mul,hp0,inv_one] at hSum
  have hScale : 1/(3/M)≤N^2 := by
    apply (div_le_iff₀ (by positivity : 0<3/M)).mpr
    have H : (1:ℝ)≤(3*N^2)/M := (le_div_iff₀ hM).mpr (by nlinarith only [hM',sq_nonneg N])
    convert H using 1
    ring
  have hMain : (∑ i∈range A,(p i)^(-(2:ℝ)))≤N^(9/4:ℝ) := by
    have hpPow (x : ℝ) (hx : 0≤x) : x^(-(2:ℝ))=(x^2)⁻¹ := by
      rw [Real.rpow_neg hx,Real.rpow_two]
    have hEq : (∑ i∈range A,p i^(-(2:ℝ)))=(∑ i∈range A,(p i^2)⁻¹) :=
      sum_congr rfl (fun i hi=>hpPow _ (hp i (mem_range.mp hi).le).le)
    rw [hEq]
    refine hSum.trans ?_
    calc
      _ ≤ (p A)⁻¹/(3/M) := div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
      _ = (p A)⁻¹*(1/(3/M)) := by ring
      _ ≤ N^(1/4:ℝ)*N^2 :=
        mul_le_mul hInv hScale (by positivity) (Real.rpow_nonneg hN.le _)
      _ = N^(9/4:ℝ) := by
        rw [←Real.rpow_two N,←Real.rpow_add hN]
        congr 1
        norm_num
  refine ⟨hMain,?_⟩
  calc
    _ ≤ ∑ i∈range A,N^(3/8:ℝ)*(p i)^(-(2:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have hiA := (mem_range.mp hi).le
      have hPow : (p i)^(-(3/2:ℝ))≤N^(3/8:ℝ) := by
        have H := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN (-(1/4:ℝ)))
          (hAll i hiA) (by norm_num : -(3/2:ℝ)≤0)
        rw [←Real.rpow_mul hN.le] at H
        convert H using 2
        norm_num
      calc
        _ = (p i)^(-(3/2:ℝ))*(p i)^(-(2:ℝ)) := by
          rw [←Real.rpow_add (hp i hiA)]
          congr 1
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (hp i hiA).le _)
    _ ≤ _ := by
      rw [←mul_sum]
      refine (mul_le_mul_of_nonneg_left hMain (Real.rpow_nonneg hN.le _)).trans_eq ?_
      rw [←Real.rpow_add hN]
      congr 1
      norm_num

theorem ordinary_quarter_propagated_rate_bills {n : ℕ} (hn : 12≤n) (P : ℝ) (hP : 0≤P) :
    let A := actualCut (1/4:ℝ) n
    let p := sharedBFLp n
    (∑ i∈range A, P*(n:ℝ)^(-(5/4:ℝ))*(p i)^(-(7/2:ℝ)))≤P*(n:ℝ)^(11/8:ℝ) ∧
    (∑ i∈range A, P*(n:ℝ)^(-(1:ℝ))*(p i)^(-(2:ℝ)))≤P*(n:ℝ)^(5/4:ℝ) ∧
    (∑ i∈range A, P^2*(p i)^(-(2:ℝ)))≤P^2*(n:ℝ)^(9/4:ℝ) := by
  intro A p
  have hN : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨h2,h7⟩ := ordinary_quarter_integer_grid_powers hn
  refine ⟨?_,?_,?_⟩
  · rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
    rw [mul_assoc,←Real.rpow_add hN]
    congr 2
    norm_num
  · rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [mul_assoc,←Real.rpow_add hN]
    congr 2
    norm_num
  · rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg P)

#print axioms ordinary_quarter_integer_grid_powers
#print axioms ordinary_quarter_propagated_rate_bills
end
end JSP960.TrueFourCycle
