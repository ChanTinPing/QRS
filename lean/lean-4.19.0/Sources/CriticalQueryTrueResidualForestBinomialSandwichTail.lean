module

public import CriticalQueryTrueResidualForestExactSliceSandwich
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_binomial_mass_mgf (N : ℕ) (q s : ℝ) :
    (∑ j∈range (N+1),forestBinomialMass N q j * Real.exp (s*(j:ℝ)))=
      (1+q*(Real.exp s-1))^N := by
  have he (j : ℕ) : Real.exp (s*(j:ℝ))=(Real.exp s)^j := by rw [mul_comm,Real.exp_natCast_mul]
  simp_rw [forestBinomialMass,he]
  have H (j : ℕ) : (N.choose j:ℝ)*q^j*(1-q)^(N-j)*(Real.exp s)^j=
      (q*Real.exp s)^j*(1-q)^(N-j)*(N.choose j:ℝ) := by rw [mul_pow]; ring
  simp_rw [H]
  rw [←add_pow]
  congr 1
  ring

theorem forest_binomial_mass_chernoff_centered (N : ℕ) (q s : ℝ)
    (hq : 0≤q) (hq1 : q≤1) (hs : |s|≤1) :
    (∑ j∈range (N+1),forestBinomialMass N q j * Real.exp (s*((j:ℝ)-(N:ℝ)*q)))≤
      Real.exp ((N:ℝ)*q*s^2) := by
  simp_rw [mul_sub,Real.exp_sub,←mul_div_assoc]
  rw [←sum_div,forest_binomial_mass_mgf]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [←Real.exp_add]
  have h := Real.add_one_le_exp (q*(Real.exp s-1))
  have hExp := forest_exp_quadratic s hs
  have hQ : 0≤1+q*(Real.exp s-1) := by
    linarith only [hq1,mul_nonneg hq (Real.exp_nonneg s)]
  have hu := pow_le_pow_left₀ hQ (by simpa only [add_comm] using h) N
  rw [←Real.exp_natCast_mul] at hu
  refine hu.trans (Real.exp_le_exp.mpr ?_)
  have H := mul_le_mul_of_nonneg_left (show Real.exp s-1≤s+s^2 by linarith only [hExp])
    (show 0≤(N:ℝ)*q by positivity)
  nlinarith only [H]

theorem forest_binomial_two_one_sided_tails (N k : ℕ) (q s : ℝ)
    (hq : 0≤q) (hq1 : q≤1) (hs : 0≤s) (hs1 : s≤1) :
    (∑ j∈(range (N+1)).filter (fun j=>k≤j),forestBinomialMass N q j)≤
      Real.exp ((N:ℝ)*q*s^2-s*((k:ℝ)-(N:ℝ)*q)) ∧
    (∑ j∈(range (N+1)).filter (fun j=>j≤k),forestBinomialMass N q j)≤
      Real.exp ((N:ℝ)*q*s^2-s*((N:ℝ)*q-(k:ℝ))) := by
  let b := forestBinomialMass N q
  have hb (j : ℕ) : 0≤b j := by
    unfold b forestBinomialMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) (pow_nonneg (sub_nonneg.mpr hq1) _)
  have hAbs : |s|≤1 := by rwa [abs_of_nonneg hs]
  have up := forest_binomial_mass_chernoff_centered N q s hq hq1 hAbs
  have down := forest_binomial_mass_chernoff_centered N q (-s) hq hq1 (by simpa only [abs_neg] using hAbs)
  let R := range (N+1)
  constructor
  · have H := Real.exp_pos (s*((k:ℝ)-(N:ℝ)*q))
    apply le_of_mul_le_mul_right _ H
    rw [←Real.exp_add]
    have he : (N:ℝ)*q*s^2-s*((k:ℝ)-(N:ℝ)*q)+s*((k:ℝ)-(N:ℝ)*q)=(N:ℝ)*q*s^2 := by ring
    rw [he,sum_mul]
    refine (sum_le_sum (s:=R.filter (fun j=>k≤j)) (g:=fun j=>b j*Real.exp (s*((j:ℝ)-(N:ℝ)*q))) (fun j hj=>?_)).trans ?_
    · have hJ : (k:ℝ)≤j := by exact_mod_cast (mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hJ _) hs)) (hb j)
    · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>mul_nonneg (hb j)
        (Real.exp_nonneg _))).trans up
  · have H := Real.exp_pos (s*((N:ℝ)*q-(k:ℝ)))
    apply le_of_mul_le_mul_right _ H
    rw [←Real.exp_add]
    have he : (N:ℝ)*q*s^2-s*((N:ℝ)*q-(k:ℝ))+s*((N:ℝ)*q-(k:ℝ))=(N:ℝ)*q*(-s)^2 := by ring
    rw [he,sum_mul]
    refine (sum_le_sum (s:=R.filter (fun j=>j≤k)) (g:=fun j=>b j*Real.exp (-s*((j:ℝ)-(N:ℝ)*q))) (fun j hj=>?_)).trans ?_
    · have hJ : (j:ℝ)≤k := by exact_mod_cast (mem_filter.mp hj).2
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hb j)
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hJ ((N:ℝ)*q)) hs
      nlinarith only [h]
    · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>mul_nonneg (hb j)
        (Real.exp_nonneg _))).trans down

#print axioms forest_binomial_two_one_sided_tails
end
end JSP960.CriticalQuery.FixedSample
