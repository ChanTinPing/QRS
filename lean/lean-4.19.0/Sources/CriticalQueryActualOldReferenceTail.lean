module

public import CriticalQueryActualOldPhysicalLiftedMean
public import CriticalQueryActualOldOverlapPower
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem nonnegative_path_mean_tail (Q : FiniteLaw Ω) (f : Ω→ℝ)
    (hf : ∀ w,0≤f w) (b : ℝ) (hb : 0<b) :
    probability Q (fun w=>b<f w) ≤ pathMean Q f/b := by
  classical
  apply (le_div_iff₀ hb).mpr
  unfold probability pathMean
  rw [sum_mul]
  apply sum_le_sum
  intro w _
  by_cases hw : b<f w
  · rw [ite_eq_left hw]
    exact mul_le_mul_of_nonneg_left hw.le (Q.nonneg w)
  · rw [ite_eq_right hw,zero_mul]
    exact mul_nonneg (Q.nonneg w) (hf w)

#print axioms nonnegative_path_mean_tail
end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 600000 in
theorem actual_physical_old_square_reference_tail
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (hLen : n≤Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (R D a b c δ η : ℝ) (hR : 1≤R) (hD : 0≤D) (hη : 0<η)
    (hK : (n:ℝ)*(Wh.cap+1)≤R^a) (hB : (Wh.B:ℝ)≤R^b)
    (hE : actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))≤D*R^(b-1))
    (h2 : (fivePatternFactor Wh.cap m 2:ℝ)≤R^c) (h3 : (fivePatternFactor Wh.cap m 3:ℝ)≤R^c)
    (hA : 5*a+2*b-4≤ -δ) (hB' : 3*a+2*b+c-3≤ -δ) (hC : 2*a+2*b+c-2≤ -δ) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let P := pathLaw (orderedLiftKernel G T W L) [] n
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    probability P (fun w=>ordinalCountScriptGood Wh.cap n [] ((countLabelEquiv n).symm w).1 ∧
      R^2*η<costSum (physicalOldLocalSquare G T W) (finalHistory n [] w))≤
      C*((D^2+D+1)*R^(-δ))/η := by
  classical
  let T := initCanonical (univ : Finset V) Wh.r hr
  let Q := pathLaw (orderedLiftKernel G T W L) [] n
  let C := ((2:ℝ)^m*4)^(10*(m+1))
  let f := liftedPhysicalOldGoodCost G T W n Wh.cap
  have hC0 : 0≤C := by dsimp [C]; positivity
  have hfB (h : List (IntegerAction W×OrderedArrival W V)) : 0≤costSum (physicalOldLocalSquare G T W) h := by
    induction h with
    | nil => simp [costSum]
    | cons _ h ih =>
      rw [costSum]
      apply add_nonneg ih
      unfold physicalOldLocalSquare
      dsimp only
      split <;> positivity
  have hf (w) : 0≤f w := by
    unfold f liftedPhysicalOldGoodCost
    split
    · exact hfB _
    · exact le_rfl
  have hp : 0<R := zero_lt_one.trans_le hR
  have hRη : 0<R^2*η := mul_pos (sq_pos_of_pos hp) hη
  have hEvent : ∀ w,ordinalCountScriptGood Wh.cap n [] ((countLabelEquiv n).symm w).1 ∧
      R^2*η<costSum (physicalOldLocalSquare G T W) (finalHistory n [] w)→R^2*η<f w := by
    rintro w ⟨hG,hX⟩
    simpa only [f,liftedPhysicalOldGoodCost,ite_eq_left hG] using hX
  apply (probability_mono Q _ _ hEvent).trans
  apply (nonnegative_path_mean_tail Q f hf _ hRη).trans
  have H := actual_physical_old_square_lifted_mean G Wh W d hr L n hLen hHalfRoot hHalfChild m hMix
  have hRate : 0≤actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1)) := by
    unfold actualIsolatedTripleRate
    positivity
  have hPoly := late_old_overlap_scaled_power R ((n:ℝ)*(Wh.cap+1)) Wh.B
    (actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))) (fivePatternFactor Wh.cap m 2)
    (fivePatternFactor Wh.cap m 3) D a b c δ hR
    (mul_nonneg (Nat.cast_nonneg n) (add_nonneg (Nat.cast_nonneg Wh.cap) zero_le_one))
    (Nat.cast_nonneg Wh.B) hRate
    (Nat.cast_nonneg (fivePatternFactor Wh.cap m 2)) (Nat.cast_nonneg (fivePatternFactor Wh.cap m 3)) hD hK hB hE h2 h3 hA hB' hC
  refine (div_le_div_of_nonneg_right H hRη.le).trans ?_
  rw [←div_div, mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly hC0) hη.le

#print axioms actual_physical_old_square_reference_tail
end
end JSP960.CriticalQuery.FixedSample
