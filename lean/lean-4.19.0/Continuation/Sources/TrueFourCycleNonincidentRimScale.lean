module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle

/-- Four root labels, an extra prescribed edge, and exact absent rim
envelopes put the full-depth budget below the target n^(3/2) scale. -/
theorem nonincident_four_root_mass_power
    (N pH p cH c S0 : ℝ) (L : ℕ) (hN : 1≤N) (hL : L≤4)
    (hpH : 0≤pH) (hp : 0≤p) (hcH : 0≤cH) (hc : 0≤c) (hS : 0≤S0)
    (hCut : pH≤cH*N^(-(1:ℝ)/2+1/10000000000))
    (hTerm : p≤c*N^(-(1:ℝ)/2)) :
    N^4*pH^(L+2)*p^(4-L)*(S0*N^(3227/8000:ℝ)) ≤
      (S0*cH^(L+2)*c^(4-L))*N^(71/50:ℝ) := by
  have hNpos : 0<N := by linarith
  let e : ℝ := -(1:ℝ)/2+1/10000000000
  let f : ℝ := -(1:ℝ)/2
  have he : pH≤cH*N^e := hCut
  have hf : p≤c*N^f := hTerm
  have hSum :
      (4:ℝ)+e*((L+2:ℕ):ℝ)+f*((4-L:ℕ):ℝ)+3227/8000 ≤ 71/50 := by
    interval_cases L <;> norm_num [e,f]
  calc
    _ ≤ N^4*(cH*N^e)^(L+2)*(c*N^f)^(4-L)*(S0*N^(3227/8000:ℝ)) := by
      gcongr
    _ = (S0*cH^(L+2)*c^(4-L))*
      N^((4:ℝ)+e*((L+2:ℕ):ℝ)+f*((4-L:ℕ):ℝ)+3227/8000) := by
      rw [mul_pow,mul_pow,←Real.rpow_natCast,←Real.rpow_natCast (N^e),
        ←Real.rpow_natCast (N^f),←Real.rpow_mul hNpos.le,←Real.rpow_mul hNpos.le,
        Real.rpow_add hNpos,Real.rpow_add hNpos,Real.rpow_add hNpos]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hSum) (by positivity)

end JSP960.TrueFourCycle
