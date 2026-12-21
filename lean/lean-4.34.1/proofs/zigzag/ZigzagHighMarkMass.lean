module

public import ZigzagHighMarkExponent
@[expose] public section

/-! Integrating the actual high-side exponent. This is the mark ratio
after evaluating the graph envelope at fixed placements. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x k b : ℕ}

def highMarkedMass (A : Finset (Finset (Fin x))) (k b : ℕ) : ℝ :=
  markMean (vertexMarkProductMass (4*b)) (fun a => exp (highMarkedExponent A k b a))

def highPairMarkRatio (A : Finset (Finset (Fin x))) (k b : ℕ) : ℝ :=
  highMarkedMass A k b/(1-topTilt x k b)^(2*k)

theorem highMarkMean_exp_pos (hb : 0 < b) (F : (Fin x → Bool × Bool) → ℝ) :
    0 < markMean (vertexMarkProductMass (4*b)) (fun a => exp (F a)) := by
  have h0 : 0 < (4:ℝ)*b := by positivity
  let a : Fin x → Bool × Bool := fun _ => (false,false)
  have nn (w : Fin x → Bool × Bool) : 0 < vertexMarkProductMass (4*b) w :=
    prod_pos fun v _ => pairMarkMass_pos h0 (w v)
  exact (mul_pos (nn a) (exp_pos _)).trans_le
    (single_le_sum (f:=fun a => vertexMarkProductMass (4*b) a*exp (F a))
      (fun w _ => mul_nonneg (nn w).le (exp_pos _).le) (mem_univ a))

theorem log_near_one_abs_le {r : ℝ} (small : |r-1| ≤ 1/2) : |log r| ≤ 2*|r-1| := by
  have h : |1-r| ≤ 1/2 := by rwa [abs_sub_comm]
  have z := abs_log_sub_add_sum_range_le (show |1-r| < 1 by linarith) 0
  simp only [sub_sub_cancel,range_zero,sum_empty,pow_one,zero_add,abs_sub_comm 1 r] at z
  have h₂ := mul_nonneg (abs_nonneg (r-1)) (show 0 ≤ 1-2*|r-1| by linarith)
  exact z.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith only [h₂]))

set_option maxHeartbeats 650000 in
theorem highPairMark_log_error (A : Finset (Finset (Fin x))) (hb : 2 ≤ b) (hxb : b ≤ x) (hk : 0 < k)
    (size : ∀ U ∈ A, U.card = b) (small : topTilt x k b*(1+4*(b:ℝ)^2) ≤ 1/2) :
    let β := topTilt x k b
    let s := actualMarkMean x k b
    let ρ := actualMarkCross x k b
    |log (highPairMarkRatio A k b)-
      (topPoissonMean x k b-2*β*A.card+log (highMarkIntegral A b β s ρ)-2*k*log (1-β))| ≤
        4*(A.card:ℝ)*(β*(1+4*(b:ℝ)^2))^3 := by
  intro β s ρ
  let W := highMarkedMass A k b
  let M := highMarkIntegral A b β s ρ
  let e := 4*(A.card:ℝ)*(β*(1+4*(b:ℝ)^2))^3
  let C := topPoissonMean x k b-2*β*A.card
  have βn : 0 ≤ β := by unfold β topTilt topPoissonMean; positivity
  have βsmall : β ≤ 1/2 := (le_mul_of_one_le_right βn (by linarith [sq_nonneg (b:ℝ)])).trans small
  have eN : 0 ≤ e := by unfold e; positivity
  have wp : 0 < W := highMarkMean_exp_pos (by omega) _
  have mp : 0 < M := highMarkMean_exp_pos (by omega) _
  have bp : 0 < 1-β := by linarith
  have nn (a : Fin x → Bool × Bool) : 0 ≤ vertexMarkProductMass (4*b) a :=
    prod_nonneg fun _ _ => (pairMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  let f (a : Fin x → Bool × Bool) := (∑ v, highLocalField A b β s v (a v)) +
    forcedQuadratic A (4*b) β a +
    ρ*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a
  have bound (a : Fin x → Bool × Bool) : |highMarkedExponent A k b a-(C+f a)| ≤ e := by
    refine (le_of_eq ?_).trans (highMarkedExponent_error A hb hxb hk size small a)
    unfold C f highMarkedExponentMain s ρ β
    congr 1
    ring
  have lo : exp (C-e)*M ≤ W := by
    unfold M W highMarkIntegral highMarkedMass markMean
    simp_rw [mul_sum,← mul_left_comm (vertexMarkProductMass _ _),← exp_add]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      change C-e+f a ≤ highMarkedExponent A k b a
      linarith only [(abs_le.mp (bound a)).1])) (nn a)
  have hi : W ≤ exp (C+e)*M := by
    unfold M W highMarkIntegral highMarkedMass markMean
    simp_rw [mul_sum,← mul_left_comm (vertexMarkProductMass _ _),← exp_add]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      change highMarkedExponent A k b a ≤ C+e+f a
      linarith only [(abs_le.mp (bound a)).2])) (nn a)
  have lo' := log_le_log (mul_pos (exp_pos _) mp) lo
  have hi' := log_le_log wp hi
  rw [log_mul (exp_pos _).ne' mp.ne',log_exp] at lo' hi'
  change |log (W/(1-β)^(2*k))-(C+log M-2*k*log (1-β))| ≤ e
  rw [log_div wp.ne' (pow_pos bp _).ne',log_pow,Nat.cast_mul,Nat.cast_ofNat,abs_le]
  constructor <;> linarith only [lo',hi']

end Response.Zigzag.Replica.FibreRepair
