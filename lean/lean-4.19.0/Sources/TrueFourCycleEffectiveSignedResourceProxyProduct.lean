module

public import TrueFourCycleEffectiveSignedResourceRow
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

theorem effective_proxy_three_product_l1 {a b c r : ℝ} (hr : 0≤r) (hr₁ : r≤1)
    (hb : |b|≤r) (hc : |c|≤r) :
    |(1+a)*(1+b)*(1+c)-1-(a+b+c)|≤3*r*(|a|+|b|+|c|) := by
  have h₁ : |a*b|≤r*|a| := by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h₂ : |a*c|≤r*|a| := by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h₃ : |b*c|≤r*|b| := by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h₄ : |a*b*c|≤r*|a| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hr₁).trans h₁)
  have hAbs := (abs_add_le (a*b+a*c+b*c) (a*b*c)).trans
    (add_le_add ((abs_add_le (a*b+a*c) (b*c)).trans
      (add_le_add (abs_add_le (a*b) (a*c)) le_rfl)) le_rfl)
  rw [show (1+a)*(1+b)*(1+c)-1-(a+b+c)=a*b+a*c+b*c+a*b*c by ring]
  exact hAbs.trans (by nlinarith only [h₁,h₂,h₃,h₄,mul_nonneg hr (abs_nonneg b),mul_nonneg hr (abs_nonneg c)])

variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]

omit [Fintype I] [Fintype T] in
theorem effective_proxy_face_product_l1 (S : Finset I) (hs : S.card=3)
    (z Z : I→ℝ) {r : ℝ} (hr : 0≤r) (hr₁ : r≤1) (hZ : ∀ e∈S,|Z e|≤r) :
    |(∏ e∈S,(1+Z e))-1-(∑ e∈S,z e)|≤
      (∑ e∈S,|Z e-z e|)+3*r*(∑ e∈S,|Z e|) := by
  have hA : |(∏ e∈S,(1+Z e))-1-(∑ e∈S,Z e)|≤3*r*(∑ e∈S,|Z e|) := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hs
    have h₁ : a∉({b,c}:Finset I) := by simp [hab,hac]
    have h₂ : b∉({c}:Finset I) := by simp [hbc]
    simp only [prod_insert h₁, prod_insert h₂, prod_singleton,
      sum_insert h₁, sum_insert h₂, sum_singleton,←mul_assoc]
    simpa only [add_assoc] using effective_proxy_three_product_l1 hr hr₁
      (hZ b (mem_insert_of_mem (mem_insert_self _ _)))
      (hZ c (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  rw [show (∏ e∈S,(1+Z e))-1-(∑ e∈S,z e)=
    (∑ e∈S,(Z e-z e))+((∏ e∈S,(1+Z e))-1-(∑ e∈S,Z e)) by rw [sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) hA)

set_option maxHeartbeats 4200000 in
theorem effective_proxy_total_product_l1 (S : T→Finset I) (hs : ∀ t,(S t).card=3)
    (z : I→ℝ) (Z w : I→T→ℝ) {D r : ℝ} (hD : 0<D) (hr : 0≤r) (hr₁ : r≤1)
    (hZ : ∀ e t,e∈S t→|Z e t|≤r) (hW : ∀ e t,e∈S t→|w e t|≤2/D)
    (hN : ∀ e,(((univ : Finset T).filter fun t=>e∈S t).card:ℝ)≤2*D) :
    let X := ∑ e,|z e|
    let Y := (∑ t,∑ e∈S t,|Z e t-z e|)/D
    (∑ e, |∑ t,if e∈S t then
      w e t*((∏ f∈S t,(1+Z f t))-1-(∑ f∈S t,z f)) else 0|)≤24*Y+36*r*X := by
  intro X Y
  let E (t : T) := ∑ e∈S t,|Z e t-z e|
  let F (t : T) := ∑ e∈S t,|Z e t|
  have hF : (∑ t,F t)≤(∑ t,E t)+2*D*X := by
    have h₁ (t : T) : F t≤E t+∑ e∈S t,|z e| := by
      unfold F E
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro e _
      have H := abs_add_le (Z e t-z e) (z e)
      rwa [sub_add_cancel] at H
    refine (sum_le_sum (fun t _=>h₁ t)).trans ?_
    rw [sum_add_distrib]
    apply add_le_add_right
    have hSwap : (∑ t,∑ e∈S t,|z e|) = ∑ e,∑ t∈(univ : Finset T).filter (fun t=>e∈S t),|z e| := by
      simp only [sum_filter]
      have h₁ (t : T) : ∑ e∈S t,|z e| = ∑ e,if e∈S t then |z e| else 0 := by
        rw [←sum_filter]
        simp
      simp_rw [h₁]
      exact sum_comm
    rw [hSwap]
    unfold X
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hN e) (abs_nonneg _)
  have hU (t : T) : 0≤E t+3*r*F t := by
    unfold E F
    exact add_nonneg (sum_nonneg (fun _ _=>abs_nonneg _))
      (mul_nonneg (by positivity) (sum_nonneg (fun _ _=>abs_nonneg _)))
  have hBound (e : I) (t : T) :
      |if e∈S t then w e t*((∏ f∈S t,(1+Z f t))-1-(∑ f∈S t,z f)) else 0| ≤
        if e∈S t then (2/D)*(E t+3*r*F t) else 0 := by
    split_ifs with ht
    · rw [abs_mul]
      exact mul_le_mul (hW e t ht) (effective_proxy_face_product_l1 (S t) (hs t) z
        (fun f=>Z f t) hr hr₁ (fun f hf=>hZ f t hf)) (abs_nonneg _) (by positivity)
    · simp
  have hXY : 0≤Y := div_nonneg (sum_nonneg fun t _=>sum_nonneg fun e _=>abs_nonneg _) hD.le
  calc
    _ ≤ ∑ e,∑ t, if e∈S t then (2/D)*(E t+3*r*F t) else 0 := by
      exact sum_le_sum fun e _=> (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _=>hBound e t)
    _ = (6/D)*((∑ t,E t)+3*r*(∑ t,F t)) := by
      rw [sum_comm]
      have h₁ (t : T) : (∑ e,if e∈S t then (2/D)*(E t+3*r*F t) else 0) =
          (6/D)*(E t+3*r*F t) := by
        rw [←sum_filter]
        simp [hs,Finset.sum_const,nsmul_eq_mul]
        ring
      simp_rw [h₁]
      rw [←mul_sum,sum_add_distrib,←mul_sum]
    _ ≤ (6/D)*((∑ t,E t)+3*r*((∑ t,E t)+2*D*X)) := by
      gcongr
    _ = (6+18*r)*Y+36*r*X := by
      unfold Y E
      field_simp [hD.ne']
      ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (show 6+18*r≤24 by linarith) hXY]

#print axioms effective_proxy_total_product_l1
end
end JSP960.TrueFourCycle
