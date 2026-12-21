module

public import Response.SATSign.SchurArm
public import Response.SATSign.ActualOrbit
@[expose] public section

namespace Response.SATSign.Schur
open Response.ER

def boundAt (k : ℕ) : Nat × Box := orbitLimits.getD k (0,⟨0,0⟩)

def zEndpoint (a : Int) (v : Int) : ℚ :=
  3*a*(v:ℚ)^2/(2*alphaScale*(orbitScale:ℚ)^2)

set_option maxRecDepth 5000 in
theorem boxData_checked (k : Fin 11) :
    boundAt k ∈ orbitLimits ∧ (boundAt k).1=k.val+1 ∧
    0 < (boundAt k).2.lo ∧
    midAt k = (zEndpoint alphaNumerators.lo (boundAt k).2.lo +
      zEndpoint alphaNumerators.hi (boundAt k).2.hi)/2 ∧
    radAt k = (zEndpoint alphaNumerators.hi (boundAt k).2.hi -
      zEndpoint alphaNumerators.lo (boundAt k).2.lo)/2 := by
  decide +kernel +revert

theorem trueZ_of_prior (ρ : Law) (hρ : InOrbitLimits ρ) {α : ℝ}
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ))
    (k : Fin 11) :
    |trueZ (3*α/2) ρ k-(midAt k:ℝ)| ≤ (radAt k:ℝ) := by
  obtain ⟨hmem,hidx,hpos,hm,hr⟩ := boxData_checked k
  let I := (boundAt k).2
  have hx := hρ (boundAt k) hmem
  have hEq : Response.SATModel.moment ρ (boundAt k).1 = lawMoment ρ (k.val+1) := by
    rw [hidx]
    rfl
  rw [hEq] at hx
  have hD : 0 < (orbitScale:ℝ) := by
    exact_mod_cast (show (0:ℤ) < orbitScale by decide)
  have hPos : 0 ≤ (I.lo:ℝ)/(orbitScale:ℝ) :=
    div_nonneg (by exact_mod_cast hpos.le) hD.le
  have h1 : (I.lo:ℝ)/(orbitScale:ℝ) ≤ lawMoment ρ (k.val+1) :=
    (div_le_iff₀ hD).mpr (by simpa [I,mul_comm] using hx.1)
  have h2 : lawMoment ρ (k.val+1) ≤ (I.hi:ℝ)/(orbitScale:ℝ) :=
    (le_div_iff₀ hD).mpr (by simpa [I,mul_comm] using hx.2)
  have hh1 : 0 ≤ (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) := by norm_num [alphaNumerators,alphaScale]
  have hr0 : 0 ≤ α := hh1.trans hL
  have hL' := mul_le_mul hL (pow_le_pow_left₀ hPos h1 2) (sq_nonneg _) hr0
  have hU' := mul_le_mul hU (pow_le_pow_left₀ (hPos.trans h1) h2 2)
    (sq_nonneg _) (hr0.trans hU)
  let L : ℝ := zEndpoint alphaNumerators.lo I.lo
  let U : ℝ := zEndpoint alphaNumerators.hi I.hi
  have castZ (a v : Int) : (zEndpoint a v:ℝ) =
      (3/2)*((a:ℝ)/(alphaScale:ℝ))*((v:ℝ)/(orbitScale:ℝ))^2 := by
    unfold zEndpoint
    push_cast
    ring_nf
  have hLB : L ≤ trueZ (3*α/2) ρ k := by
    rw [show L=(zEndpoint alphaNumerators.lo I.lo:ℝ) from rfl,castZ,trueZ]
    linarith only [hL']
  have hUB : trueZ (3*α/2) ρ k ≤ U := by
    rw [show U=(zEndpoint alphaNumerators.hi I.hi:ℝ) from rfl,castZ,trueZ]
    linarith only [hU']
  rw [hm,hr]
  push_cast
  change |trueZ (3*α/2) ρ k-(L+U)/2| ≤ (U-L)/2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Response.SATSign.Schur
