module

public import CriticalQueryActualLateNativeCyclicPGWTraceGate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 5100000 in
/-- A fixed terminal sixth-trace gate controls all near-full adaptive
holes at once, since each positive closed walk in a hole is also a
positive closed walk of the host. -/
theorem native_cyclic_trace_hole_budget
    (G : SimpleGraph V) (H : Finset V) (d a s lam : ℝ) (φ : H→ℝ)
    (hd : 0<d) (ha : 0≤a) (hs : 0≤s) (hsU : s≤1/4) (haS : a/5≤s^2)
    (hMode : d*(1-s)≤lam) (hφ : ∀ x,0<φ x)
    (hGate : forestTraceControl univ G d a) :
    forestWalkTrace univ (forestPerronTransition (fun (x y : H)=>forestAdjMatrix G x y) lam φ) 6-1≤
      128*s+8*a := by
  let m := forestActualMeanDegree univ G
  let A := forestAdjMatrix G
  have hl : 0<lam := (mul_pos hd (by linarith only [hsU])).trans_le hMode
  have hO (x y : V) : 0≤A x y := by unfold A forestAdjMatrix; split <;> norm_num
  obtain ⟨_,hM,hEx⟩ := hGate
  have hM' : (m-d)^2≤(s*d)^2 := by
    refine hM.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right haS (sq_nonneg d)]
  have hm : m≤d*(1+s) := by
    have hAbs : |m-d|≤s*d := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      exact hM'
    nlinarith only [(abs_le.mp hAbs).2]
  have hA : forestClosedSixMass (univ : Finset V) A≤
      d^6*((1+s)^6+a) := by
    have hPow := pow_le_pow_left₀ (forest_actual_mean_degree_nonneg (univ:Finset V) G) hm 6
    rw [mul_pow] at hPow
    linarith only [hEx,hPow]
  have hB : d^6*(1-s)^6≤lam^6 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd.le (by linarith only [hsU])) hMode 6
  have hD : (1-s)^6≥1/8 := by
    have h := pow_le_pow_left₀ (show 0≤(3/4:ℝ) by norm_num)
      (show (3/4:ℝ)≤1-s by linarith only [hsU]) 6
    nlinarith only [h]
  have hs3 : s^3≤s/16 := by
    have h := pow_le_pow_left₀ hs hsU 2
    nlinarith only [mul_le_mul_of_nonneg_right h hs]
  have hs5 : s^5≤s/256 := by
    have h := pow_le_pow_left₀ hs hsU 4
    nlinarith only [mul_le_mul_of_nonneg_right h hs]
  have hDiff : (1+s)^6-(1-s)^6≤16*s := by nlinarith only [hs,hs3,hs5]
  have hCmp : (1+s)^6+a≤(1+128*s+8*a)*(1-s)^6 := by
    have h := mul_le_mul_of_nonneg_left hD (show 0≤128*s+8*a by positivity)
    nlinarith only [h,hDiff]
  have h := forest_perron_six_trace_from_host H univ (subset_univ _) A lam φ hO hl hφ
  have hUpper : forestClosedSixMass (univ : Finset V) A/lam^6≤1+128*s+8*a := by
    apply (div_le_iff₀ (pow_pos hl _)).mpr
    refine hA.trans ((mul_le_mul_of_nonneg_left hCmp (by positivity)).trans ?_)
    calc
      _ = (1+128*s+8*a)*(d^6*(1-s)^6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  linarith only [h,hUpper]

#print axioms native_cyclic_trace_hole_budget
end
end JSP960.CriticalQuery.FixedSample
