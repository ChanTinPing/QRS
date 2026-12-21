module

public import ZigzagForcedLogMarks
@[expose] public section

/-! The fully forced log product and exact mixed intensity give the
high-side local field and its two residual terms. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x k b : ℕ}

theorem occupancy_weighted_sum (A : Finset (Finset (Fin x))) (w : Fin x → ℝ) :
    (∑ U ∈ A, ∑ v ∈ U, w v) = ∑ v, (vertexOccupancy A v:ℝ)*w v := by
  have e (U : Finset (Fin x)) : (∑ v ∈ U, w v) = ∑ v, if v ∈ U then w v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,vertexOccupancy]

def highMarkedExponent (A : Finset (Finset (Fin x))) (k b : ℕ) (a : Fin x → Bool × Bool) : ℝ :=
  highTagCrossMass b (topTilt x k b) a + highForcedLog A b (topTilt x k b) a

def highMarkedExponentMain (A : Finset (Finset (Fin x))) (k b : ℕ) (a : Fin x → Bool × Bool) : ℝ :=
  let β := topTilt x k b
  let s := actualMarkMean x k b
  topPoissonMean x k b-2*β*A.card+(∑ v, highLocalField A b β s v (a v)) +
    forcedQuadratic A (4*b) β a+
    actualMarkCross x k b*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a

theorem highMarkedExponent_error (A : Finset (Finset (Fin x))) (hb : 2 ≤ b) (hxb : b ≤ x) (hk : 0 < k)
    (size : ∀ U ∈ A, U.card = b) (small : topTilt x k b*(1+4*(b:ℝ)^2) ≤ 1/2) (a : Fin x → Bool × Bool) :
    |highMarkedExponent A k b a-highMarkedExponentMain A k b a| ≤
      4*(A.card:ℝ)*(topTilt x k b*(1+4*(b:ℝ)^2))^3 := by
  let β := topTilt x k b
  let s := actualMarkMean x k b
  let R := actualMarkCross x k b
  let Q := forcedQuadratic A (4*b) β a
  let L := highForcedLog A b β a
  let w (v : Fin x) := markSide (4*b) true (a v)
  let z (v : Fin x) := markSide (4*b) false (a v)
  let cross := offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a
  let pen := ∑ U ∈ A, (highTagProb b β a true U+highTagProb b β a false U)
  have p : pen = 2*β*A.card+β*(∑ v, (vertexOccupancy A v:ℝ)*(w v+z v)) := by
    unfold pen highTagProb
    change (∑ U ∈ A, (β*(1+∑ v ∈ U, w v)+β*(1+∑ v ∈ U, z v))) = _
    simp_rw [mul_add,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,occupancy_weighted_sum]
    ring
  have main : (∑ v, highLocalField A b β s v (a v)) = s*(∑ v, (w v+z v+w v*z v))-
      β*(∑ v, (vertexOccupancy A v:ℝ)*(w v+z v)) := by
    have e (v : Fin x) : highLocalField A b β s v (a v) =
        s*(w v+z v+w v*z v)-β*(vertexOccupancy A v:ℝ)*(w v+z v) := by
      unfold highLocalField localMark w z markSide
      simp only [ite_false,ite_true,Bool.false_eq_true]
      ring
    simp_rw [e,mul_assoc,sum_sub_distrib,← mul_sum]
  have get : highTagCrossMass b β a = topPoissonMean x k b+s*(∑ v, (w v+z v+w v*z v))+R*cross :=
    highTagCrossMass_eq hb hxb hk a
  have gap := highForcedLog_error A (by omega) size (show 0 ≤ β by unfold β topTilt topPoissonMean; positivity) small a
  unfold highMarkedExponent highMarkedExponentMain
  change |highTagCrossMass b β a+L-
    (topPoissonMean x k b-2*β*A.card+(∑ v, highLocalField A b β s v (a v))+Q+R*cross)| ≤ _
  rw [get,main]
  refine (le_of_eq ?_).trans gap
  change |_| = |L-(-pen+Q)|
  rw [p]
  congr 1
  ring

end Response.Zigzag.Replica.FibreRepair
