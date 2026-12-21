module

public import Response.SATSign.ExpFull
public import Response.SATSign.Machin
@[expose] public section

/-! Setup for the gamma quadrature weights. Two grids are deliberate:
the transcendental setup runs at 448 bits; the orbit later runs at 108. -/
namespace Response.SATSign
set_option exponentiation.threshold 512

def Box.divPos (I : Box) (k : ℤ) : Box := ⟨I.lo/k, ceilDiv I.hi k⟩

theorem Box.holds_divPos {I : Box} {d k : ℤ} {x : ℝ}
    (hk : 0 < k) (hx : I.Holds d x) : (I.divPos k).Holds d (x/(k:ℝ)) := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  constructor
  · refine (floor_le_div I.lo hk).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hx.1 hk'.le
  · refine le_trans ?_ (div_le_ceil I.hi hk)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hx.2 hk'.le

def Box.mulGrid (d : ℤ) (I J : Box) : Box := (I.mul J).rescale (d*d) d

theorem Box.holds_mulGrid {d : ℤ} {I J : Box} {x y : ℝ}
    (hd : 0 < d) (hx : I.Holds d x) (hy : J.Holds d y) :
    (I.mulGrid d J).Holds d (x*y) :=
  Box.holds_rescale (mul_pos hd hd) hd.le (Box.holds_mul hx hy)

def expSmallOn (d : ℤ) (n : ℕ) (I : Box) : Box :=
  ⟨expLo d I.lo n, expLo d I.hi n + 2*(n+1 : ℕ)+2⟩

theorem expSmallOn_sound {d : ℤ} {n : ℕ} {I : Box} {x : ℝ}
    (hd : 0 < d) (h0 : 0 ≤ I.lo) (h1 : 4*I.hi ≤ d)
    (ht : d ≤ 4^(n+1) * ((n+1).factorial : ℤ))
    (hx : I.Holds d x) : (expSmallOn d n I).Holds d (Real.exp x) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm : I.lo ≤ I.hi := by exact_mod_cast hx.1.trans hx.2
  have hLo := expLo_bounds d I.lo n hd h0 (by omega) ht
  have hHi := expLo_bounds d I.hi n hd (h0.trans hm) h1 ht
  have hxl : (I.lo : ℝ) / (d : ℝ) ≤ x := (div_le_iff₀ hd').2 (by simpa [mul_comm] using hx.1)
  have hxh : x ≤ (I.hi : ℝ) / (d : ℝ) := (le_div_iff₀ hd').2 (by simpa [mul_comm] using hx.2)
  exact ⟨hLo.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxl) hd'.le),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxh) hd'.le).trans hHi.2⟩

def meshScale : ℤ := 2^448

def piMesh : Box := piGrid meshScale

/-- Match the published upper padding of 150 grid units. -/
def meshSmallExp : Box :=
  let I := expSmallOn meshScale 72 (piMesh.divPos 16)
  ⟨I.lo,I.hi+2⟩

def baseMesh : Box := meshSmallExp.squareGrid meshScale

theorem piMesh_checked :
    3*meshScale < piMesh.lo ∧ piMesh.hi < 4*meshScale ∧ piMesh.hi-piMesh.lo < 5000 := by
  decide +kernel

theorem baseMesh_sound : baseMesh.Holds meshScale (Real.exp (Real.pi/8)) := by
  have hd : 0 < meshScale := by decide
  have hπ := piGrid_sound meshScale hd.le
  have harg : (piMesh.divPos 16).Holds meshScale (Real.pi/16) :=
    Box.holds_divPos (by decide) hπ
  have hfloor : 0 ≤ (piMesh.divPos 16).lo := by decide +kernel
  have hceil : 4*(piMesh.divPos 16).hi ≤ meshScale := by decide +kernel
  have ht : meshScale ≤ 4^(72+1) * ((72+1).factorial : ℤ) := by decide +kernel
  have hE := expSmallOn_sound hd hfloor hceil ht harg
  have hN : 0 ≤ meshSmallExp.lo :=
    hd.le.trans (expLo_ge_scale meshScale _ hd.le hfloor 72)
  have hE' : meshSmallExp.Holds meshScale (Real.exp (Real.pi/16)) := by
    refine ⟨hE.1,?_⟩
    have he : ((expSmallOn meshScale 72 (piMesh.divPos 16)).hi:ℝ) ≤ (meshSmallExp.hi:ℝ) := by
      unfold meshSmallExp
      push_cast
      linarith
    exact hE.2.trans he
  have h := Box.holds_squareGrid hd hN hE'
  rw [← Real.exp_add, show Real.pi/16+Real.pi/16 = Real.pi/8 by ring] at h
  exact h

def meshPower : ℕ → Box
  | 0 => ⟨meshScale,meshScale⟩
  | j+1 => (meshPower j).mulGrid meshScale baseMesh

theorem meshPower_sound (j : ℕ) :
    (meshPower j).Holds meshScale (Real.exp ((j : ℝ)*Real.pi/8)) := by
  induction j with
  | zero => simp [meshPower,Box.Holds]
  | succ j ih =>
    have hh := Box.holds_mulGrid (by decide : 0 < meshScale) ih baseMesh_sound
    rw [← Real.exp_add] at hh
    simpa [meshPower, Nat.cast_succ, add_mul, add_div] using hh

end Response.SATSign
