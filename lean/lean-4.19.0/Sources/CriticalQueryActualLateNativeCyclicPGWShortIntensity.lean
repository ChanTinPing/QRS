module

public import CriticalQueryActualLateNativeCyclicPGWShortOmission
public import CriticalQueryTrueResidualForestNativeRingIntensity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 5500000 in
theorem native_short_full_ring_calibration (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (d e : ℝ) (hd : 0<d) (he : 0≤e) (he1 : e≤1/4)
    (hl : 1≤e*d) (hV : 0<(Fintype.card V:ℝ))
    (hD : ∀x, d*(1-e)≤degreeReal G x ∧ degreeReal G x≤d*(1+e))
    (hP : ∀x y,x≠y→(1-e)*(d^3/Fintype.card V)≤residualSimpleThreePaths G x y ∧
      residualSimpleThreePaths G x y≤(1+e)*(d^3/Fintype.card V)) :
    (∀ k∈({4,5} : Finset ℕ),
      |2*(k:ℝ)*(forestCoreCatalogLength G k).card-d^k|≤10*e*d^k) := by
  let N := (Fintype.card V:ℝ)
  let L := (1-e)*(d^3/N)
  let U := (1+e)*(d^3/N)
  have hL : 0≤L := by unfold L; exact mul_nonneg (by linarith) (by positivity)
  have hU : 0≤U := by unfold U; positivity
  obtain ⟨h₄,h₅⟩ := forest_short_chordless_core_p3 G hTF L U hP
  have hlo : N*(d*(1-e))≤∑ x,degreeReal G x := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s:=(univ:Finset V)) (fun x _=>(hD x).1)
  have hhi : (∑ x,degreeReal G x)≤N*(d*(1+e)) := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s:=(univ:Finset V)) (fun x _=>(hD x).2)
  have hSub (x : V) : d*(1-2*e)≤degreeReal G x-1 := by nlinarith only [(hD x).1,hl]
  have hSub0 : 0≤d*(1-2*e) := mul_nonneg hd.le (by linarith only [he1])
  have hX0 (x : V) : 0≤degreeReal G x := by unfold degreeReal; positivity
  have hQuadL : N*(d*(1-e)*(d*(1-2*e)))≤∑ x,degreeReal G x*(degreeReal G x-1) := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s:=(univ:Finset V))
      (fun x _=>mul_le_mul (hD x).1 (hSub x) hSub0 (hX0 x))
  have hQuadU : (∑ x,degreeReal G x*(degreeReal G x-1))≤N*(d*(1+e)*(d*(1+e))) := by
    simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s:=(univ:Finset V))
      (fun x _=>mul_le_mul (hD x).2 (show degreeReal G x-1≤d*(1+e) by linarith only [(hD x).2])
        (hSub0.trans (hSub x)) (by positivity))
  have h₄L := (mul_le_mul_of_nonneg_left hlo hL).trans h₄.1
  have h₄U := h₄.2.trans (mul_le_mul_of_nonneg_left hhi hU)
  have h₅L := (mul_le_mul_of_nonneg_left hQuadL hL).trans h₅.1
  have h₅U := h₅.2.trans (mul_le_mul_of_nonneg_left hQuadU hU)
  have h4a : L*(N*(d*(1-e)))=d^4*((1-e)^2) := by
    unfold L N
    field_simp [hV.ne']
    ring
  have h4b : U*(N*(d*(1+e)))=d^4*((1+e)^2) := by
    unfold U N
    field_simp [hV.ne']
    ring
  have h5a : L*(N*(d*(1-e)*(d*(1-2*e))))=d^5*((1-e)^2*(1-2*e)) := by
    unfold L N
    field_simp [hV.ne']
    ring
  have h5b : U*(N*(d*(1+e)*(d*(1+e))))=d^5*((1+e)^3) := by
    unfold U N
    field_simp [hV.ne']
    ring
  rw [h4a] at h₄L
  rw [h4b] at h₄U
  rw [h5a] at h₅L
  rw [h5b] at h₅U
  have hE2 : e^2≤e/4 := by nlinarith only [mul_nonneg he (sub_nonneg.mpr he1)]
  have hE3 : e^3≤e^2/4 := by nlinarith only [mul_nonneg (sq_nonneg e) (sub_nonneg.mpr he1)]
  have hA : (1-10*e)≤(1-e)^2*(1-2*e) := by nlinarith only [he,hE2,hE3,sq_nonneg e]
  have hB : (1+e)^3≤(1+10*e) := by nlinarith only [he,hE2,hE3]
  have hC : (1-10*e)≤(1-e)^2 := by nlinarith only [he,sq_nonneg e]
  have hD' : (1+e)^2≤(1+10*e) := by nlinarith only [he,hE2]
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · norm_num
    rw [abs_le]
    constructor
    · nlinarith only [h₄L,mul_le_mul_of_nonneg_left hC (show 0≤d^4 by positivity)]
    · nlinarith only [h₄U,mul_le_mul_of_nonneg_left hD' (show 0≤d^4 by positivity)]
  · norm_num
    rw [abs_le]
    constructor
    · nlinarith only [h₅L,mul_le_mul_of_nonneg_left hA (show 0≤d^5 by positivity)]
    · nlinarith only [h₅U,mul_le_mul_of_nonneg_left hB (show 0≤d^5 by positivity)]

#print axioms native_short_full_ring_calibration
end
end JSP960.CriticalQuery.FixedSample
