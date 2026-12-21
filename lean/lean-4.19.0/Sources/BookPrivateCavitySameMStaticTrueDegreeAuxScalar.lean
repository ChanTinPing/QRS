module

public import BookPrivateCavitySameMStaticTrueDegreeAuxGeometry
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.CriticalQuery.FixedSample JSP960.TerminalInvariants
open scoped BigOperators
noncomputable section

theorem uniform_three_ratio_bounds (m r : ℕ) (hm : r+3≤m) :
    1-3*(r:ℝ)/((m:ℝ)-2) ≤ (((m-r).choose 3:ℕ):ℝ)/(m.choose 3:ℝ) ∧
      (((m-r).choose 3:ℕ):ℝ)/(m.choose 3:ℝ)≤Real.exp (-3*(r:ℝ)/(m:ℝ)) := by
  have hm' : (r:ℝ)+3≤(m:ℝ) := by exact_mod_cast hm
  have ht : 3≤m-r := by omega
  rw [forest_hypergeom_avoid_product m r 3 ht]
  rw [prod_range_succ,prod_range_succ,prod_range_succ,prod_range_zero]
  norm_num
  let s : ℝ := r
  let d : ℝ := m
  let a := s/d
  let b := s/(d-1)
  let c := s/(d-2)
  change 1 ≤ (1-a)*(1-b)*(1-c)+3*s/(d-2) ∧
    (1-a)*(1-b)*(1-c)≤Real.exp (-(3*s)/d)
  rw [←sub_le_iff_le_add]
  have hs : 0≤s := by positivity
  have hd0 : 0<d := by dsimp [d]; linarith
  have hd1 : 0<d-1 := by linarith
  have hd2 : 0<d-2 := by linarith
  have ha : 0≤a := div_nonneg hs hd0.le
  have hb : 0≤b := div_nonneg hs hd1.le
  have hc : 0≤c := div_nonneg hs hd2.le
  have h1 : c≤1 := (div_le_one hd2).mpr (by dsimp [s,d]; linarith)
  have hab : a≤b := div_le_div_of_nonneg_left hs hd1 (by linarith)
  have hbc : b≤c := div_le_div_of_nonneg_left hs hd2 (by linarith)
  have ha1 := hab.trans (hbc.trans h1)
  have hb1 := hbc.trans h1
  constructor
  · have hsub : 0≤1-c := by linarith
    have hPoly : 1-a-b-c≤(1-a)*(1-b)*(1-c) := by
      have hR : (1-a-b-c)+a*b*(1-c)+(a+b)*c=(1-a)*(1-b)*(1-c) := by ring
      rw [←hR]
      exact le_add_of_nonneg_right (by positivity) |> (le_add_of_nonneg_right (by positivity : 0≤a*b*(1-c))).trans
    have h3 : 1-3*s/(d-2)≤1-a-b-c := by
      rw [mul_div_assoc]
      change 1-3*c≤_
      linarith only [hab,hbc]
    exact h3.trans hPoly
  · have hEx (x : ℝ) (hx : x≤1) : 0≤1-x ∧ 1-x≤Real.exp (-x) :=
      ⟨by linarith,by linarith only [Real.add_one_le_exp (-x)]⟩
    obtain ⟨a0,a1⟩ := hEx a ha1
    obtain ⟨b0,b1⟩ := hEx b hb1
    obtain ⟨c0,c1⟩ := hEx c h1
    refine (mul_le_mul (mul_le_mul a1 b1 b0 (Real.exp_nonneg _)) c1 c0
      (by positivity)).trans ?_
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [neg_div,mul_div_assoc]
    change -a + -b + -c ≤ -(3*a)
    linarith only [hab,hbc]

theorem aux_nohit_upper_power {h α hMax : ℝ} (hh : 0≤h) (hm : h≤hMax) (hm1 : hMax<1)
    (hα : 0≤α) :
    Real.exp (-α*h)≤(1-h)^(α*(1-hMax)) := by
  have hh1 := hm.trans_lt hm1
  have hPos : 0<1-h := by linarith
  have hF : α*(1-hMax)≤α*(1-h) := mul_le_mul_of_nonneg_left (by linarith) hα
  rw [Real.rpow_def_of_pos hPos]
  apply Real.exp_le_exp.mpr
  have hx := mul_le_mul_of_nonneg_right (t4_log_one_sub_lower hh hh1)
    (mul_nonneg hα (by linarith : 0≤1-h))
  have he : -h/(1-h)*(α*(1-h))= -α*h := by field_simp; ring
  rw [he] at hx
  have hL : Real.log (1-h)≤0 := Real.log_nonpos hPos.le (by linarith)
  exact hx.trans (mul_le_mul_of_nonpos_left hF hL)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
