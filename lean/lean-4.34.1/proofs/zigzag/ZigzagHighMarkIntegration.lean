module

public import ZigzagHighMarkWindow
@[expose] public section

/-! The actual two top-class families in high-side equations (6)-(7).
The remaining mark factor is uniformly one in relative scale. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x b : ℕ}

def highMarkIntegral (A : Finset (Finset (Fin x))) (b : ℕ) (β s ρ : ℝ) : ℝ :=
  markMean (vertexMarkProductMass (4*b))
    (fun a => exp ((∑ v, highLocalField A b β s v (a v)) +
      forcedQuadratic A (4*b) β a +
      ρ*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a))

def highMarkMainFactor (A : Finset (Finset (Fin x))) (b : ℕ) (β s : ℝ) : ℝ :=
  exp (-β^2*(A.card:ℝ)*((b:ℝ)+1))*
    ∏ v : Fin x, localPartitionFactor (4*b) (s-β*vertexOccupancy A v) s

theorem highMarkIntegral_ratio (A : Finset (Finset (Fin x))) (hb : 0 < b) (β s ρ : ℝ) :
    highMarkIntegral A b β s ρ/highMarkMainFactor A b β s =
      markMean (highTiltedMarkMass A b β s) (fun a => exp (highMarkResidual A b β ρ a)) := by
  let μ (_ : Fin x) := pairMarkMass (4*b)
  let L := highLocalField A b β s
  let N := ∏ v : Fin x, localPartitionFactor (4*b) (s-β*vertexOccupancy A v) s
  let m := -β^2*(A.card:ℝ)*((b:ℝ)+1)
  let w := fun a : Fin x → Bool × Bool => exp (highMarkResidual A b β ρ a)
  have r : 0 < (4:ℝ)*b := by exact_mod_cast (show 0 < 4*b by positivity)
  have norm : 0 < N := prod_pos fun _ _ => localPartitionFactor_pos r _ _
  have eq := markTilt_reweight μ L (fun _ a => (pairMarkMass_pos r a).le) (fun _ => pairMarkMass_total _)
    (fun a => exp m*w a)
  have same (a : Fin x → Bool × Bool) :
      exp (∑ v, L v (a v))*(exp m*w a) =
        exp ((∑ v, L v (a v))+forcedQuadratic A (4*b) β a+
          ρ*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a) := by
    unfold m w highMarkResidual
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have product : (∏ v, markTiltNormaliser (μ v) (L v)) = N := rfl
  simp_rw [same] at eq
  rw [product] at eq
  have en : highMarkIntegral A b β s ρ = N*markMean (highTiltedMarkMass A b β s) (fun a => exp m*w a) := by
    convert eq using 1
    · exact markMean_fintype_irrel _ _ _ _
    · exact congrArg (N*·) (markMean_fintype_irrel _ _ _ _)
  rw [en]
  change N*markMean (highTiltedMarkMass A b β s) (fun a => exp m*w a)/(exp m*N) = _
  unfold markMean
  simp_rw [mul_left_comm (highTiltedMarkMass _ _ _ _ _) (exp m),← mul_sum]
  field_simp [norm.ne',(exp_pos m).ne']
  ring

def actualMarkCross (x k b : ℕ) : ℝ := actualMarkMean x k b*((b:ℝ)-1)/((x:ℝ)-1)

set_option maxHeartbeats 650000 in
theorem actualHighMarkIntegral_window {u x k b : ℕ → ℕ} {δ : ℝ}
    (hu : Tendsto u atTop atTop) (hx : OrderAt u (fun i => (x i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hβ : OrderAt u (fun i => topTilt (x i) (k i) (b i)) (-δ))
    (phase : 1/3 < δ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ P Q : Finset (Finset (Fin (x i))),
      (P : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      (Q : Set (Finset (Fin (x i)))).PairwiseDisjoint id →
      P.card = k i → 0 < k i → (∀ U ∈ P ∪ Q, U.card = b i) →
      |highMarkIntegral (P ∪ Q) (b i) (topTilt (x i) (k i) (b i)) (actualMarkMean (x i) (k i) (b i))
          (actualMarkCross (x i) (k i) (b i))/
        highMarkMainFactor (P ∪ Q) (b i) (topTilt (x i) (k i) (b i)) (actualMarkMean (x i) (k i) (b i))-1| ≤ ε := by
  let ρmax (i : ℕ) := 2*topTilt (x i) (k i) (b i)*(b i:ℝ)/(x i:ℝ)
  have hρ : OrderAt u ρmax (-1-δ) := by
    have h := (((OrderAt.fixed hu (show (0:ℝ) < 2 by norm_num)).mul hβ).mul hb).div hx
    convert h using 1
    ring
  filter_upwards [highMarkResidual_window hu hx hb hβ hρ phase ep,hb.pos,
    (OrderAt.fixed hu (show (0:ℝ)<2 by norm_num)).smaller hx hu zero_lt_one] with
    i H bp xb P Q pd qd psize kp size
  have hb' : 0 < b i := by exact_mod_cast bp
  have hx' : 0 < x i := by exact_mod_cast (show (0:ℝ) < x i by linarith)
  let s := actualMarkMean (x i) (k i) (b i)
  let β := topTilt (x i) (k i) (b i)
  let ρ := actualMarkCross (x i) (k i) (b i)
  have sn : 0 ≤ s := actualMarkMean_nn _ _ _
  have sb : s ≤ β := actualMarkMean_le pd psize (fun U hU => size U (mem_union_left _ hU)) hx' kp
  have ρn : 0 ≤ ρ := div_nonneg (mul_nonneg sn (sub_nonneg.mpr (by exact_mod_cast hb'))) (by linarith)
  have ρb : ρ ≤ ρmax i := by
    unfold ρ actualMarkCross
    change s*((b i:ℝ)-1)/((x i:ℝ)-1) ≤ 2*β*b i/(x i:ℝ)
    have den : 0 < (x i:ℝ)-1 := by linarith
    have y1 : 0 ≤ (b i:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hb')
    refine (div_le_div_of_nonneg_right (mul_le_mul sb (sub_le_self _ zero_le_one) y1 (sn.trans sb)) den.le).trans ?_
    rw [div_le_div_iff₀ den (by linarith : (0:ℝ) < x i)]
    nlinarith only [mul_nonneg (mul_nonneg (sn.trans sb) (Nat.cast_nonneg (α:=ℝ) (b i))) (show (0:ℝ)≤x i-2 by linarith)]
  rw [highMarkIntegral_ratio _ hb']
  exact H (P ∪ Q) size (occupancy_union_bound pd qd) s sn sb ρ ρn ρb

end Response.Zigzag.Replica.FibreRepair
