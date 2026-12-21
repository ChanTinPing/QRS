module

public import TrueFourCycleNativeLateExteriorScalarSlack
public import TrueFourCycleNativeLateTetraExteriorPrice
@[expose] public section

/-! Paying both the free final chart vertex and the choice of
tetrahedron label adds (np²)². The following generic inequality
keeps the factorial constants opaque to Lean's ring normalizer. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 5000000 in
theorem late_tetra_exterior_extra_two_labels_series
    {N p D row V U R : ℝ}
    (hN : 0≤N) (hp : 0≤p) (hD : 1024≤D) (hLive : N*p^2≤2*D)
    (hRow : 0≤row) (hRow' : row≤3*D) (hV : 1≤V) (hU : 0≤U) (hR : 1≤R)
    (B S E L : ℕ) :
    let α := paidWindowMass D 1
    let C := 3*V*U
    (N*(∑ b∈Finset.range B,∑ s∈Finset.range S,
      (N* (V*N)^b * (R+(b:ℝ))^E)* p^(9+2*b) *
        (3*row)^s*U^(b+s)*(α^(b+s-L)/((b+s-L).factorial:ℝ)))) ≤
      p^5*(2*D)^(L+2)*(R^(E+L)*((E+L).factorial:ℝ)*Real.exp 1)^3*
        Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D)) := by
  intro α C
  have hD0 : 0≤D := by linarith
  have hV0 : 0≤V := by linarith
  have hR0 : 0≤R := by linarith
  have hα : 0≤α := (paid_window_small_on_unit hD (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
  let charge (b s : ℕ) := α^(b+s-L)/((b+s-L).factorial:ℝ)
  have hCh (b s : ℕ) : 0≤charge b s := div_nonneg (pow_nonneg hα _) (Nat.cast_nonneg _)
  let f (b s : ℕ) := (R+(b:ℝ)+(s:ℝ))^E*C^(b+s)*N^b*p^(5+2*b)*(3*D)^s*charge b s
  have hComp (b s : ℕ) :
      N*((N*(V*N)^b*(R+(b:ℝ))^E)*p^(9+2*b)*(3*row)^s*U^(b+s)*charge b s) ≤
      (2*D)^2*f b s := by
    let rr := (R+(b:ℝ))^E
    let rr' := (R+(b:ℝ)+(s:ℝ))^E
    let zz := N^b*p^(5+2*b)*U^(b+s)*charge b s
    have hrr : rr≤rr' := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) s]) _
    have hzz : 0≤zz := mul_nonneg (by positivity) (hCh b s)
    have hVb : V^b≤V^(b+s) := pow_le_pow_right₀ hV (Nat.le_add_right ..)
    have h3 : (3:ℝ)^s≤3^(b+s) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)
    have hnr : (3*row)^s≤(3:ℝ)^s*(3*D)^s := by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hn : (N*p^2)^2≤(2*D)^2 := pow_le_pow_left₀ (by positivity) hLive _
    calc
      _ = rr*(N*p^2)^2*V^b*(3*row)^s*zz := by
        unfold rr zz
        rw [show 9+2*b=5+2*b+2*2 by omega,pow_add p,pow_mul p 2 2,mul_pow N,mul_pow V]
        ring
      _ ≤ rr'*(2*D)^2*V^(b+s)*((3:ℝ)^s*(3*D)^s)*zz := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul (mul_le_mul hrr hn (by positivity) (by positivity))
            hVb (by positivity) (by positivity)) hnr (by positivity) (by positivity)) hzz
      _ ≤ rr'*(2*D)^2*V^(b+s)*((3:ℝ)^(b+s)*(3*D)^s)*zz := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity)) hzz
      _ = _ := by
        unfold rr' zz f C
        rw [mul_pow (3*V),mul_pow (3:ℝ)]
        ring
  have hS := late_actual_mixed_bounded_missing_payments hN hp hD (show 0≤C by positivity)
    hR hLive 1 B S E L (fun a b s=>a+b+s-L) (by intro a b s; change a+b+s-L≤a+b+s ∧ a+b+s-(a+b+s-L)≤L; omega)
  simp only [Finset.range_one,Finset.sum_singleton,zero_add,Nat.cast_zero,add_zero] at hS
  have hf : (∑ b∈Finset.range B,∑ s∈Finset.range S,f b s)≤
    p^5*(2*D)^L*(R^(E+L)*((E+L).factorial:ℝ)*Real.exp 1)^3*
      Real.exp ((7/2)*Real.exp 1*C*Real.log (1+2*D)) := hS
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun b _=>Finset.sum_le_sum (fun s _=>hComp b s))).trans ?_
  simp only [←Finset.mul_sum]
  rw [pow_add]
  have hm := mul_le_mul_of_nonneg_left hf (show 0≤(2*D)^2 by positivity)
  convert hm using 1
  ring

end
end JSP960.TrueFourCycle
