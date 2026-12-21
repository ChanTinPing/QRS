module

public import Response.SAT.Op
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

namespace Response.SAT.Blind
open MeasureTheory Finset Filter Set intervalIntegral
open Response.ER (UnitInterval Law)

noncomputable def bridgePoint (z Z r : ℝ) := z+r*(Z-z)

/-- The two-point affine Taylor formula, including z=0 or Z=1. -/
theorem bridgeTaylor (z Z : ℝ) (s : ℕ) :
    (∫ r in (0:ℝ)..1,(1-r)*(Z-z)^2*((s:ℝ)+2)*(s+1)*(bridgePoint z Z r)^s)
    = Z^(s+2)-z^(s+2)-((s:ℝ)+2)*z^(s+1)*(Z-z) := by
  let f (r : ℝ) := bridgePoint z Z r
  let F (r : ℝ) := (f r)^(s+2)+(1-r)*((s:ℝ)+2)*(Z-z)*(f r)^(s+1)
  have hf (r : ℝ) : HasDerivAt f (Z-z) r := by
    unfold f bridgePoint
    simpa only [id,one_mul] using (((hasDerivAt_id r).mul_const (Z-z)).const_add z)
  have hD (r : ℝ) : HasDerivAt F ((1-r)*(Z-z)^2*((s:ℝ)+2)*(s+1)*(f r)^s) r := by
    unfold F
    convert ((hf r).pow (s+2)).add
      ((((hasDerivAt_id r).const_sub 1).mul_const ((s:ℝ)+2)).mul_const (Z-z) |>.mul ((hf r).pow (s+1))) using 1
    · funext x
      simp only [id,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
    · simp only [id,Pi.mul_apply,Pi.pow_apply,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
        Nat.add_sub_cancel,show s+2-1=s+1 by omega]
      ring
  have hI : IntervalIntegrable
      (fun r:ℝ=>(1-r)*(Z-z)^2*((s:ℝ)+2)*(s+1)*(f r)^s) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f bridgePoint; fun_prop) 0 1
  rw [integral_eq_sub_of_hasDerivAt (fun x _=>hD x) hI]
  simp [F,f,bridgePoint]
  ring

end Response.SAT.Blind
