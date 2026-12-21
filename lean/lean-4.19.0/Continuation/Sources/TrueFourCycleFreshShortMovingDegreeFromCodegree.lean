module

public import TrueFourCyclePrefixSignedGradientNative
public import TrueFourCycleFreshShortGridGradientMargin
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V]

def offFreshAdjRow (A : V→V→ℝ) (x : V) : ℝ := ∑ y, A x y

/-- The normalization is exact on each actual host: there is no
gain from swapping two stochastic estimates. This is A(A²1)=A²(A1). -/
theorem off_fresh_adj_square_row_assoc (A : V→V→ℝ) (x : V) :
    ∑ y,A x y*(∑ z,signedSquare A y z) =
      ∑ y,signedSquare A x y*offFreshAdjRow A y := by
  unfold signedSquare offFreshAdjRow
  simp only [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ y,∑ a,∑ z,A x y*(A y a*A a z) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = ∑ a,∑ y,∑ z,A x y*(A y a*A a z) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      ring

/-- Deterministic scalar part of the actual moving-degree upgrade.
The global max-degree cap is not an input: it is recovered from
nonnegative degrees and the raw codegree residual inequality. -/
theorem off_fresh_moving_degree_scalar {d x ε h : ℝ}
    (hd : 0≤d) (hx : 0≤x) (hε : 0≤ε) (hh : 0<h)
    (hSmall : ε+1/h≤1/4)
    (hErr : |x-d|≤ε*(x+d)+x/h) :
    |x-d|≤(3*ε+2/h)*d := by
  have hb := (abs_le.mp hErr).2
  have hx₂ : x≤2*d := by
    have hmul : ε*x+x/h≤(1/4)*x := by
      calc
        _ = (ε+1/h)*x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hSmall hx
    have hε1 : ε≤1/4 := by linarith [one_div_nonneg.mpr hh.le]
    have hmul' := mul_le_mul_of_nonneg_right hε1 hd
    have hb' : x-d≤(ε*x+x/h)+ε*d := hb.trans_eq (by ring)
    have hBound := hb'.trans (add_le_add hmul hmul')
    linarith only [hBound,hd]
  have h' : ε*(x+d)≤ε*(3*d) := mul_le_mul_of_nonneg_left (by linarith only [hx₂]) hε
  have h'' := div_le_div_of_nonneg_right hx₂ hh.le
  exact hErr.trans ((add_le_add h' h'').trans_eq (by ring))

end
end JSP960.TrueFourCycle
