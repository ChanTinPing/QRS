module

public import ZigzagPosMomSquare
@[expose] public section

/-! The integrated estimate XI (14), with an arbitrary positive
coefficient of √S in the error. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def diagCost (x b k : ℕ) :=
  ((x:ℝ)^2*(fBound x b)^2+1)+(1+3*x*(topTilt x k b)^2)

theorem diagCost_window {x b k : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, diagCost (x i) (b i) (k i) ≤ ε*scale (x i) (b i) (k i) := by
  have X := OrderAt.base h.large
  have U := OrderAt.fixed h.large zero_lt_one
  have V := OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)
  have a := ((X.nat 2).mul ((fBound_order h).nat 2)).add U h.large
  have c := U.add ((V.mul X).mul ((topTilt_order h hk).nat 2)) h.large
  have e := (a.add c h.large).smaller ((OrderAt.fixed h.large ep).mul (scale_order h hk))
    h.large (max_lt (max_lt (by norm_num;linarith) (by linarith))
      (max_lt (by linarith) (by norm_num;linarith)))
  exact e.mono fun _ q => q.le

set_option maxHeartbeats 1000000 in
theorem square_window {x b k : ℕ → ℕ} {δ ε : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))} {f : ℕ}, Shape P (b i) (k i) → (internal P).card = f →
      finiteMean (fun G => (mix (b i) (k i) P (rawTilt (x i) f) G)^2 * undo (b i) (k i) G) ≤
        exp (-(topPoissonMean (x i) (k i) (b i))/2+ε*scale (x i) (b i) (k i))*
          highGraphSingleBenchmark (x i) (k i) (b i) f := by
  have ee : 0 < ε/2 := by positivity
  have β := (topTilt_order h hk).smaller (OrderAt.fixed h.large zero_lt_one) h.large (by linarith)
  filter_upwards [peak_geometry h,β,undo_window h hk (fBound_order h) lo hi ee,
    diagonal_window h hk lo,diagCost_window h hk lo hi ee] with i geo βp one mass cost P f p pf
  have hx : 2 ≤ x i := by omega
  let T := rawTilt (x i) f
  let β := topTilt (x i) (k i) (b i)
  have pos : 0 ≤ (1-β)^(k i) := pow_nonneg (sub_pos.mpr βp).le _
  have cap := rawTilt_bound hx p pf
  have e := square_integral (by omega : 0 < b i) pf (fun g w => one p cap g w)
  refine e.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass p)
    (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← benchmark_eq (pairs_pos hx),← mul_assoc (exp (pairBase _ _ _)),← mul_assoc,
    ← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ pos
  apply exp_le_exp.mpr
  have e₁ := pairBase_le (x i) f
  have e₂ := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (cap.trans (le_abs_self _)))
    (sq_nonneg (x i:ℝ))
  unfold diagCost at cost
  linarith only [cost,e₁,e₂]

#print axioms square_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
