module

public import Response.SATSign.Interval
@[expose] public section

/-! Rounded rational pieces identical to the mesh definitions, without importing its transcendental quadrature. -/
namespace Response.SATSign
def Box.dotDivPos (I : Box) (k : ℤ) : Box := ⟨I.lo/k, ceilDiv I.hi k⟩

theorem Box.holds_dotDivPos {I : Box} {d k : ℤ} {x : ℝ}
    (hk : 0 < k) (hx : I.Holds d x) : (I.dotDivPos k).Holds d (x/(k:ℝ)) := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · refine (floor_le_div I.lo hk).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hx.1 hk'.le
  · refine le_trans ?_ (div_le_ceil I.hi hk)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hx.2 hk'.le

def Box.dotMulGrid (d : ℤ) (I J : Box) : Box := (I.mul J).rescale (d*d) d

theorem Box.holds_dotMulGrid {d : ℤ} {I J : Box} {x y : ℝ}
    (hd : 0 < d) (hx : I.Holds d x) (hy : J.Holds d y) :
    (I.dotMulGrid d J).Holds d (x*y) :=
  Box.holds_rescale (mul_pos hd hd) hd.le (Box.holds_mul hx hy)

end Response.SATSign
