module

public import TrueFourCycleEffectiveRelativeCoreReindex
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

set_option maxHeartbeats 1400000 in
theorem effective_core_depth_factorial_tail (C : Catalog (E:=E) (T:=T))
    (K : C(ClockWindow,(E×T)→ℝ)) (hK : Tendsto C.depthMap atTop (𝓝 K))
    {B : ℝ} (hB : 0≤B) (hRow : ∀ e,((C.offers e).card:ℝ)≤B)
    (d : ℕ) (hd : 4*B≤(d:ℝ)+2) :
    dist (C.depthMap d) K≤2*((2*B)^d/(Nat.factorial (d+1):ℝ)) := by
  let A := fun m : ℕ=>(2*B)^m/(Nat.factorial (m+1):ℝ)
  have hStep (m : ℕ) (hm : d ≤ m) : A (m+1)≤ A m/2 := by
    have hF : 0<(Nat.factorial (m+1):ℝ) := by exact_mod_cast Nat.factorial_pos (m+1)
    have h2 : 0<(m:ℝ)+2 := by positivity
    have hId : A (m+1)=A m*(2*B/((m:ℝ)+2)) := by
      unfold A
      rw [show m+1+1=m+2 by omega, Nat.factorial_succ (m+1)]
      push_cast
      rw [pow_succ]
      field_simp
      left
      ring
    rw [hId]
    have hm' : 4*B≤(m:ℝ)+2 := hd.trans (add_le_add_right (by exact_mod_cast hm) 2)
    have hd' : 2*B/((m:ℝ)+2)≤1/2 := (div_le_iff₀ h2).mpr (by linarith only [hm'])
    have H := mul_le_mul_of_nonneg_left hd' (show 0≤ A m by unfold A; positivity)
    simpa only [div_eq_mul_inv,one_mul] using H
  have hGeo (n : ℕ) : A (d+n)≤ A d/2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = A (d+n+1) := by congr 1
        _ ≤ A (d+n)/2 := hStep (d+n) (by omega)
        _ ≤ (A d/2^n)/2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ,div_div]
  let f := fun n : ℕ=>C.depthMap (d+n)
  have hF : Tendsto f atTop (𝓝 K) := by
    have H : Tendsto (fun n : ℕ=>d+n) atTop atTop := by
      rw [tendsto_atTop]
      intro r
      filter_upwards [eventually_ge_atTop r] with n hn
      omega
    exact hK.comp H
  have hG (n : ℕ) : dist (f n) (f (n+1))≤(2*A d)/2/2^n := by
    change dist (C.depthMap (d+n)) (C.depthMap (d+(n+1)))≤_
    rw [show d+(n+1)=d+n+1 by omega,show 2*A d/2=A d by ring]
    exact (depthMap_dist_le C hB hRow (d+n)).trans (hGeo n)
  simpa only [f,Nat.add_zero] using dist_le_of_le_geometric_two_of_tendsto₀ hG hF

#print axioms effective_core_depth_factorial_tail
end
end JSP960.TrueFourCycle
