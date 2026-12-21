module

public import CriticalQueryTrueResidualActualMeanCenteredGram
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem residual_simple_three_le_walks (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) : residualSimpleThreePaths G x z≤residualThreeWalks G x z := by
  unfold residualSimpleThreePaths residualThreeWalks
  split
  · exact sum_nonneg (fun u _=>Nat.cast_nonneg _)
  · calc
      _ ≤ ∑ u∈(neighbors G z).erase x,residualRawTwoWalks G u x := by
        apply sum_le_sum
        intro u _
        unfold residualRawTwoWalks
        exact_mod_cast card_le_card (erase_subset z (hostHits G u (neighbors G x)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun u _ _=>Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem residual_raw_column_calibrated (G : SimpleGraph V) [DecidableRel G.Adj]
    (d κ : ℝ) (hd : 0≤d) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hReg : ∀ v, (1-κ)*d≤degreeReal G v ∧ degreeReal G v≤(1+κ)*d) (x : V) :
    ((1-κ)*d)^2/(Fintype.card V:ℝ)≤residualRawColumnMean G x ∧
    residualRawColumnMean G x≤((1+κ)*d)^2/(Fintype.card V:ℝ) := by
  unfold residualRawColumnMean
  rw [residualRawTwoWalks_column_sum]
  have hL := sum_le_sum (s:=neighbors G x) (fun v _=>(hReg v).1)
  have hU := sum_le_sum (s:=neighbors G x) (fun v _=>(hReg v).2)
  simp only [sum_const,nsmul_eq_mul] at hL hU
  change degreeReal G x*((1-κ)*d)≤_ at hL
  change _≤degreeReal G x*((1+κ)*d) at hU
  constructor
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right (hReg x).1 (mul_nonneg (sub_nonneg.mpr hκ1) hd)).trans hL
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [pow_two]
    exact hU.trans (mul_le_mul_of_nonneg_right (hReg x).2 (mul_nonneg (by linarith) hd))

theorem residual_centered_gram_from_uniform_paths
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (d κ B : ℝ) (hd : 0≤d) (hκ : 0≤κ) (hκ4 : κ≤1/4) (hB0 : 0≤B)
    (hReg : ∀ v, (1-κ)*d≤degreeReal G v ∧ degreeReal G v≤(1+κ)*d)
    (hB : ∀ x y,x≠y → residualRawTwoWalks G x y≤B)
    (hPath : ∀ x z,x≠z→
      (1-κ)*d^3/(Fintype.card V:ℝ)≤residualSimpleThreePaths G x z ∧
        residualSimpleThreePaths G x z≤(1+κ)*d^3/(Fintype.card V:ℝ)) :
    ∀ x y,x≠y→ |residualColumnGram (residualMeanCenteredCodegree G) x y|≤
      2*d*(5*κ*d^3/(Fintype.card V:ℝ))+4*d*B+8*d^3/(Fintype.card V:ℝ) := by
  intro x y hxy
  let n : ℝ := Fintype.card V
  let E := 5*κ*d^3/n
  let m := residualRawColumnMean G x
  have hN : 0<n := by
    haveI : Nonempty V := ⟨x⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hE : 0≤E := by dsimp only [E]; positivity
  have hΔ (v : V) : degreeReal G v≤2*d :=
    (hReg v).2.trans (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hM := residual_raw_column_calibrated G d κ hd hκ (by linarith) hReg x
  change ((1-κ)*d)^2/n≤m ∧ m≤((1+κ)*d)^2/n at hM
  have hm0 : 0≤m := (div_nonneg (sq_nonneg _) hN.le).trans hM.1
  have hm (z : V) : (1-κ)^3*d^3/n≤m*degreeReal G z ∧
      m*degreeReal G z≤(1+κ)^3*d^3/n := by
    have hD0 (z) : 0≤degreeReal G z := Nat.cast_nonneg _
    constructor
    · have hp := mul_le_mul hM.1 (hReg z).1 (mul_nonneg (by linarith) hd) hm0
      convert hp using 1
      ring
    · have hp := mul_le_mul hM.2 (hReg z).2 (hD0 z) (div_nonneg (sq_nonneg _) hN.le)
      convert hp using 1
      ring
  have hL : (1+κ)^3-(1-κ)≤5*κ := by
    have h₁ := mul_le_mul_of_nonneg_right hκ4 hκ
    have h₂ := mul_le_mul_of_nonneg_right hκ4 (sq_nonneg κ)
    nlinarith only [h₁,h₂,hκ]
  have hU : (1+κ)-(1-κ)^3≤5*κ := by
    have h₁ := mul_le_mul_of_nonneg_right hκ4 (sq_nonneg κ)
    nlinarith only [h₁,hκ,sq_nonneg κ]
  have eq (z : V) (hz : z≠x) :
      m*degreeReal G z-E≤residualSimpleThreePaths G x z ∧
      residualSimpleThreePaths G x z≤m*degreeReal G z+E := by
    have he := hPath x z hz.symm
    have h₁ := mul_le_mul_of_nonneg_right hL (div_nonneg (pow_nonneg hd 3) hN.le)
    have h₂ := mul_le_mul_of_nonneg_right hU (div_nonneg (pow_nonneg hd 3) hN.le)
    change (1-κ)*d^3/n≤_ ∧ _≤(1+κ)*d^3/n at he
    dsimp only [E]
    have h₃ := (hm z).1
    have h₄ := (hm z).2
    simp only [mul_div_assoc,sub_mul,sub_div] at he h₃ h₄ h₁ h₂ ⊢
    constructor <;> linarith only [he.1,he.2,h₃,h₄,h₁,h₂]
  have hp (z : V) : residualSimpleThreePaths G x z≤residualRawColumnMean G x*degreeReal G z+E := by
    by_cases hz : z=x
    · subst z
      simp only [residualSimpleThreePaths,if_pos rfl]
      exact add_nonneg (mul_nonneg hm0 (Nat.cast_nonneg _)) hE
    · exact (eq z hz).2
  have hUp : residualColumnGram (residualMeanCenteredCodegree G) x y≤2*d*E+2*(2*d)*B := by
    have h3 (z : V) : residualThreeWalks G x z≤
        m*degreeReal G z+E+(if G.Adj x z then 2*(2*d) else 0) := by
      refine (residualThreeWalks_simple_bound G hTF x z).trans (add_le_add (hp z) ?_)
      split
      · linarith only [hΔ x,hΔ z]
      · rfl
    rw [residual_mean_centered_gram_identity G x y hN.ne',
      residualRawTwoWalks_gram_last_edge,residualRawTwoWalks_column_sum]
    have hSum := sum_le_sum (s:=neighbors G y) (fun z _=>h3 z)
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hSum
    have hAdd : (∑ z∈neighbors G y,if G.Adj x z then 2*(2*d) else 0)=
        residualRawTwoWalks G x y*(2*(2*d)) := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    rw [hAdd] at hSum
    have he := mul_le_mul_of_nonneg_right (hΔ y) hE
    have hf := mul_le_mul_of_nonneg_right (hB x y hxy) (by positivity : 0≤2*(2*d))
    change ((neighbors G y).card:ℝ)*E≤2*d*E at he
    linarith only [hSum,he,hf]
  have hLo (z : V) : m*degreeReal G z-E-(if z=x then m*degreeReal G x else 0)≤
      residualThreeWalks G x z := by
    by_cases hz : z=x
    · subst z
      simp only [if_pos True.intro]
      have hO := residualThreeWalks_self_zero G hTF x
      linarith only [hO,hE]
    · rw [if_neg hz,sub_zero]
      exact (eq z hz).1.trans (residual_simple_three_le_walks G x z)
  have hLoSum := sum_le_sum (s:=neighbors G y) (fun z _=>hLo z)
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,sum_ite_eq',mul_one] at hLoSum
  have hSmall : (if x∈neighbors G y then m*degreeReal G x else 0)≤8*d^3/n := by
    have hm' : m≤(2*d)^2/n :=
      hM.2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg (by linarith) hd) (mul_le_mul_of_nonneg_right (by linarith) hd) 2) hN.le)
    have hz := mul_le_mul hm' (hΔ x) (show 0≤degreeReal G x from Nat.cast_nonneg _) (by positivity)
    split
    · calc
        _≤((2*d)^2/n)*(2*d) := hz
        _=_ := by ring
    · positivity
  have hLo' : -(2*d*E+8*d^3/n)≤residualColumnGram (residualMeanCenteredCodegree G) x y := by
    rw [residual_mean_centered_gram_identity G x y hN.ne',residualRawTwoWalks_gram_last_edge,
      residualRawTwoWalks_column_sum]
    have he := mul_le_mul_of_nonneg_right (hΔ y) hE
    change ((neighbors G y).card:ℝ)*E≤2*d*E at he
    linarith only [hLoSum,hSmall,he]
  rw [abs_le]
  have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hd) hB0
  have h2 : 0≤8*d^3/n := by positivity
  dsimp only [E,n] at *
  constructor <;> linarith only [hLo',hUp,h1,h2]

#print axioms residual_centered_gram_from_uniform_paths
end
end JSP960.CriticalQuery.FixedSample

