module

public import ERReverseTilt
@[expose] public section

/-! Disintegrate a physical star at one socket, preserving an arbitrary
bounded test of the other incoming letters and of the bare histories.
The reverse half only changes a scalar tilt. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} (hk : 2 ≤ k)

def cavityMass (u : Inputs n) (x : Option (Fin k)) (w : Word k n) :=
  (product hk u).w w * readLetter x (physicalMissing w) / ER.Z k (inputs u)

theorem cavity_nn (u : Inputs n) (x : Option (Fin k)) (w : Word k n) :
    0 ≤ cavityMass hk u x w := div_nonneg
  (mul_nonneg ((product hk u).nonneg w) (read_letter_nn _ _)) (z_pos hk _).le

theorem cavity_sum (u : Inputs n) (x : Option (Fin k)) :
    ∑ w, cavityMass hk u x w = (theta hk (message hk u)).w x := by
  unfold cavityMass
  rw [← sum_div,← avg,read_cavity,mul_div_cancel_left₀ _ (z_pos hk u).ne']

theorem cavity_cont (x : Option (Fin k)) (w : Word k n) :
    Continuous (fun u => cavityMass hk u x w) := by
  refine Continuous.div ?_ (continuous_Z hk n) fun u => (z_pos hk u).ne'
  apply Continuous.mul _ continuous_const
  change Continuous (fun u : Inputs n => ∏ i, (theta hk (u i)).w (w i))
  exact continuous_finsetProd _ fun i _ => (theta_cont hk (w i)).comp (continuous_apply i)

def cavityTest (u : Inputs n) (x : Option (Fin k)) (g : Word k n → ℝ) :=
  ∑ w, cavityMass hk u x w * g w

theorem cavityTest_cont (x : Option (Fin k)) (g : Word k n → ℝ) :
    Continuous (fun u => cavityTest hk u x g) :=
  continuous_finsetSum _ fun w _ => (cavity_cont hk x w).mul continuous_const

theorem cavity_read (u : Inputs (n+1)) (b : Fin (n+1)) (x y : Option (Fin k))
    (g : Word k n → ℝ) :
    avg (conditional hk u)
      (fun w => if outgoing w b = x ∧ w b = y then g (tail b w) else 0) =
      compatible x y * tilted hk y (message hk (tail b u)) (u b) *
        cavityTest hk (tail b u) x g := by
  let f (w : Word k (n+1)) := ER.live (physicalMissing w) *
    ((if outgoing w b = x ∧ w b = y then 1 else 0) * g (tail b w))
  have read : avg (conditional hk u)
      (fun w => if outgoing w b = x ∧ w b = y then g (tail b w) else 0) =
      avg (product hk u) f / ER.Z k (inputs u) := by
    simp only [conditional,avg,f,sum_div,div_mul_eq_mul_div,mul_assoc,ite_mul,one_mul,zero_mul]
  rw [read,product_drop hk u b,avg,sum_eq_single y]
  · have eq (w : Word k n) :
        f (put b y w) = compatible x y * readLetter x (physicalMissing w) * g w := by
      have atb : put b y w b = y := by simp [put]
      have ht : tail b (put b y w) = w := by funext a; simp [tail,put]
      unfold f
      simp only [ht,atb,and_true]
      rw [← mul_assoc,output_live]
    rw [socket_factor hk u b,avg,cavityTest,mul_sum,sum_div,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [eq]
    unfold tilted Reverse.inv cavityMass
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · intro a _ ne
    simp [f,put,ne]
  · simp

#print axioms cavity_read
end Response.ERLower.WordKernel
