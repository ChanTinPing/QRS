module

public import TrueFourCycleEffectiveSignedResourceProxyAuxScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]

theorem effective_proxy_absolute_face_total (S : T→Finset I) {D : ℝ} (hD : 0<D)
    (hN : ∀ e,(((univ : Finset T).filter fun t=>e∈S t).card:ℝ)≤2*D)
    (z : I→ℝ) (Z : I→T→ℝ) :
    let X := ∑ e,|z e|
    let Y := (∑ t,∑ e∈S t,|Z e t-z e|)/D
    (∑ t,∑ e∈S t,|Z e t|)≤D*(Y+2*X) := by
  intro X Y
  have h₁ (t : T) : (∑ e∈S t,|Z e t|)≤(∑ e∈S t,|Z e t-z e|)+(∑ e∈S t,|z e|) := by
    rw [←sum_add_distrib]
    exact sum_le_sum fun e _=>by simpa only [sub_add_cancel] using abs_add_le (Z e t-z e) (z e)
  have hSwap : (∑ t,∑ e∈S t,|z e|) = ∑ e,∑ t∈(univ : Finset T).filter (fun t=>e∈S t),|z e| := by
    simp only [sum_filter]
    have h₁ (t : T) : ∑ e∈S t,|z e| = ∑ e,if e∈S t then |z e| else 0 := by
      rw [←sum_filter]
      simp
    simp_rw [h₁]
    exact sum_comm
  have h₂ : (∑ t,∑ e∈S t,|z e|)≤2*D*X := by
    rw [hSwap]
    unfold X
    rw [mul_sum]
    exact sum_le_sum fun e _=>by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hN e) (abs_nonneg _)
  refine (sum_le_sum (fun t _=>h₁ t)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add_right h₂ _).trans_eq (by unfold Y; field_simp [hD.ne'])

set_option maxHeartbeats 5000000 in
/-- Aggregate the proxy's gate-history errors without paying a second
unconstrained triangle factor. Both sibling labels lie in the same face. -/
theorem effective_proxy_aux_history_sum (S : T→Finset I) (hS : ∀ t,(S t).card=3)
    {D u : ℝ} (hD : 0<D) (hu : 0≤u)
    (hN : ∀ e,(((univ : Finset T).filter fun t=>e∈S t).card:ℝ)≤2*D)
    (z : ℝ→I→ℝ) (Z : ℝ→I→T→ℝ)
    (hzc : ∀ e,Continuous (fun v=>z v e)) (hZc : ∀ e t,Continuous (fun v=>Z v e t))
    (l r : I→T→I)
    (hL : ∀ e t,e ∈ S t → l e t ∈ S t) (hR : ∀ e t,e ∈ S t → r e t ∈ S t)
    (A H : I→T→ℝ)
    (hI : ∀ e t, e∈S t→
      |Z u e t-z u e|≤4*(A e t+(8/D)*∫ v in (0:ℝ)..u,(|Z v (l e t) t|+|Z v (r e t) t|))+H e t)
    :
    let X := fun v=>∑ e,|z v e|
    let Y := fun v=>(∑ t,∑ e∈S t,|Z v e t-z v e|)/D
    Y u≤((∑ t,∑ e∈S t,(4*A e t+H e t))/D) +
      (384/D)*(∫ v in (0:ℝ)..u,X v+Y v) := by
  intro X Y
  let V := fun (v : ℝ) (t : T) (e : I)=>|Z v (l e t) t|+|Z v (r e t) t|
  have hV (t : T) (e : I) : Continuous (fun v=>V v t e) :=
    (hZc _ _).abs.add (hZc _ _).abs
  have hVsum (v : ℝ) :
      (∑ t,∑ e∈S t,V v t e)≤6*D*(Y v+2*X v) := by
    calc
      _ ≤ ∑ t,∑ _e∈S t,2*(∑ j∈S t,|Z v j t|) := by
        apply sum_le_sum
        intro t _
        apply sum_le_sum
        intro e he
        exact (add_le_add (single_le_sum (f:=fun j : I=>|Z v j t|) (fun _ _=>abs_nonneg _) (hL e t he))
          (single_le_sum (f:=fun j : I=>|Z v j t|) (fun _ _=>abs_nonneg _) (hR e t he))).trans_eq (by ring)
      _ = 6*(∑ t,∑ j∈S t,|Z v j t|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        simp only [sum_const,hS,nsmul_eq_mul,Nat.cast_ofNat]
        ring
      _ ≤ _ :=
        (mul_le_mul_of_nonneg_left (effective_proxy_absolute_face_total S hD hN (z v) (Z v)) (by norm_num)).trans_eq
          (by ring)
  have hIc : Continuous (fun v=>∑ t,∑ e∈S t,V v t e) :=
    continuous_finsetSum _ (fun t _=>continuous_finsetSum _ (fun e _=>hV t e))
  have hXc : Continuous X := continuous_finsetSum _ (fun e _=>(hzc e).abs)
  have hYc : Continuous Y :=
    (continuous_finsetSum _ (fun t _=>continuous_finsetSum _ (fun e _=>
      ((hZc e t).sub (hzc e)).abs))).div_const D
  have hZi (v : ℝ) : 0≤Y v := div_nonneg
    (sum_nonneg fun t _=>sum_nonneg fun e _=>abs_nonneg _) hD.le
  have hInt (v : ℝ) (_ : v∈Icc 0 u) :
      (∑ t,∑ e∈S t,V v t e)≤12*D*(X v+Y v) := by
    have H := mul_nonneg (show 0≤6*D by positivity) (hZi v)
    linarith only [hVsum v,H]
  have hFinalInt : (∫ v in (0:ℝ)..u, ∑ t, ∑ e∈S t, V v t e) ≤
      ∫ v in (0:ℝ)..u, 12 * D * (X v + Y v) :=
    intervalIntegral.integral_mono_on hu (hIc.intervalIntegrable 0 u)
      ((continuous_const.mul (hXc.add hYc)).intervalIntegrable 0 u) hInt
  have hSumInt : (∑ t,∑ e∈S t,∫ v in (0:ℝ)..u,V v t e) =
      ∫ v in (0:ℝ)..u,∑ t,∑ e∈S t,V v t e := by
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro t _
      rw [intervalIntegral.integral_finsetSum]
      exact fun e _=>(hV t e).intervalIntegrable 0 u
    · exact fun t _=>(continuous_finsetSum _ (fun e _=>hV t e)).intervalIntegrable 0 u
  have hLocal : (∑ t,∑ e∈S t,|Z u e t-z u e|)≤
      (∑ t,∑ e∈S t,(4*A e t+H e t))+ (32/D)*(∑ t,∑ e∈S t,∫ v in (0:ℝ)..u,V v t e) := by
    have H₁ (e : I) (t : T) (he : e∈S t) : |Z u e t-z u e|≤
        (4*A e t+H e t)+(32/D)*(∫ v in (0:ℝ)..u,V v t e) :=
      (hI e t he).trans_eq (by unfold V; ring)
    simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun t _=>sum_le_sum fun e he=>H₁ e t he
  unfold Y
  refine (div_le_div_of_nonneg_right hLocal hD.le).trans ?_
  rw [hSumInt]
  rw [intervalIntegral.integral_const_mul] at hFinalInt
  refine (div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hFinalInt (by positivity)) _) hD.le).trans_eq ?_
  change (_ + 32/D * (12*D * (∫ v in (0:ℝ)..u, X v+(∑ t,∑ e∈S t,|Z v e t-z v e|)/D)))/D=_
  field_simp [hD.ne']
  ring

#print axioms effective_proxy_aux_history_sum
end
end JSP960.TrueFourCycle
