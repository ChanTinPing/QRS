module

public import TrueFourCycleIndependentOffNativeOrdinaryRepeatPartition
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The two formal-disjoint nonminimal bins share a two-width saving.
For distinct physical focuses the marker has width 1 and two old
slots are enough. For equal focuses the marker costs a whole row and
a third old slot must actually be paid. -/
def offNativeDisjointRepeatQuota (equal : Bool) : ℕ := if equal then 3 else 2

def offNativeDisjointRepeatMarkWidth (equal : Bool) (L : ℕ) : ℕ := if equal then L else 1

theorem off_native_disjoint_repeat_slot_price
    (equal : Bool) (u s fresh L : ℕ) (p : ℝ) (hp : 0≤p) (hpL : p≤L)
    (hTag : fresh+offNativeDisjointRepeatQuota equal=u-s)
    (hs : s≤u) :
    (L:ℝ)^fresh * p^s * (offNativeDisjointRepeatMarkWidth equal L:ℝ) ≤
      (L:ℝ)^(u-2) := by
  have hL : 0≤(L:ℝ) := Nat.cast_nonneg _
  have hPrice := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpL s) (pow_nonneg hL fresh))
    (Nat.cast_nonneg (offNativeDisjointRepeatMarkWidth equal L))
  refine hPrice.trans_eq ?_
  cases equal
  · simp [offNativeDisjointRepeatQuota] at hTag
    simp [offNativeDisjointRepeatMarkWidth,←pow_add]
    congr 1
    omega
  · simp [offNativeDisjointRepeatQuota] at hTag
    simp [offNativeDisjointRepeatMarkWidth,←pow_add]
    rw [←pow_succ]
    congr 1
    omega

/-- Whole positive plan entropy and the two-arm clock have a
two-width envelope. This is independent of any signed cancellation. -/
theorem off_native_disjoint_full_clock_scalar (h η S : ℝ)
    (hh : 1≤h) (hη : η*S≤1) (hS : 2*S=Real.log (1+2*h)) :
    Real.exp (4*(S*(1+η)))≤9*Real.exp 4*h^2 := by
  have hE : Real.exp (2*(S*(1+η)))≤3*Real.exp 2*h := by
    rw [show 2*(S*(1+η))=2*S+2*(η*S) by ring,Real.exp_add,hS,Real.exp_log (by positivity)]
    exact (mul_le_mul (show 1+2*h≤3*h by linarith)
      (Real.exp_le_exp.mpr (by linarith : 2*(η*S)≤2)) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  have hSq := pow_le_pow_left₀ (Real.exp_nonneg _) hE 2
  calc
    Real.exp (4*(S*(1+η))) = (Real.exp (2*(S*(1+η))))^2 := by
      rw [pow_two,←Real.exp_add]
      congr 1
      ring
    _ ≤ (3*Real.exp 2*h)^2 := hSq
    _ = _ := by rw [mul_pow,mul_pow,pow_two (Real.exp 2),←Real.exp_add]; norm_num

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
