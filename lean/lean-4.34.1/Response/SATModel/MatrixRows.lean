module

public import Response.SATModel.IntegralRows
@[expose] public section

/-!
# The exact integer code for the baseline matrix

The same row function yields the two probes and the entire compression:
for the latter one extracts one more power. No sign condition on an
individual mixed coefficient is used.
-/
noncomputable section
namespace Response.SATModel.Field.Poles
open Real Finset

def coeff (u : Counts) (m j : ℕ) := (u (j+1) : ℝ) / (2^m*2^(j+1))

def fromPoles (i j : ℕ) :=
  0.16 * ((if i=j then 1 else 0)/((i:ℝ)+1)) +
  0.84 * ((coeff (iter plus (i+1)) (i+1) j + coeff (iter minus (i+1)) (i+1) j)/((i:ℝ)+1)) -
  0.16 * (coeff (iter plus i) i j - 2*coeff (iter plus (i+1)) (i+1) j +
    coeff (iter plus (i+2)) (i+2) j + coeff (iter minus (i+1)) (i+1) j -
    coeff (iter minus (i+2)) (i+2) j)

theorem scaled {u : Counts} {y a : ℝ} {m : ℕ}
    (hu : Expand u y ((2:ℝ)^m*a)) (h₀ : u 0 = 1) :
    HasSum (fun j => coeff u m j * y^(j+1)) (a-0.5^m) := by
  have h := hu.positive h₀ m
  rw [sub_div,mul_div_cancel_left₀ _ (by positivity),show (1:ℝ)/2^m=0.5^m by rw [show (0.5:ℝ)=1/2 by norm_num,div_pow,one_pow]] at h
  exact h

theorem fromPoles_series (i : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun j => fromPoles i j * y^(j+1)) (envelopeRow i y) := by
  have hH := expand_plus hy
  have hL := expand_minus hy
  have h₁ := hH.power (i+1)
  have h₂ := hL.power (i+1)
  rw [mul_pow] at h₁ h₂
  have h₀ := hH.power i
  have h₃ := hH.power (i+2)
  have h₄ := hL.power (i+2)
  rw [mul_pow] at h₀ h₃ h₄
  have eH (m : ℕ) := head_iter (show plus 0=1 from rfl) m
  have eL (m : ℕ) := head_iter (show minus 0=1 from rfl) m
  have e₁ := scaled h₁ (eH _)
  have e₂ := scaled h₂ (eL _)
  have e₃ := scaled h₃ (eH _)
  have e₄ := scaled h₄ (eL _)
  have e₅ := scaled h₀ (eH _)
  have e₀ : HasSum (fun j => (if i=j then (1:ℝ) else 0) * y^(j+1)) (y^(i+1)) := by
    simpa using (hasSum_single i (f := fun j => (if i=j then (1:ℝ) else 0) * y^(j+1))
      (fun b hb => by simp [Ne.symm hb]) (SummationFilter.unconditional ℕ))
  have K := (((e₀.div_const ((i:ℝ)+1)).mul_left 0.16).add
    (((e₁.add e₂).div_const ((i:ℝ)+1)).mul_left 0.84)).sub (((((e₅.sub (e₁.mul_left 2)).add e₃).add e₂).sub e₄).mul_left 0.16)
  convert K using 1
  · funext j
    unfold fromPoles
    ring
  unfold envelopeRow logRow poleRow
  unfold cold
  ring

theorem top62_eq (i j : ℕ) : top62 i j = fromPoles i j := by
  rw [top62,envelope_tested.passive.symm]
  apply series_ext (f := fun k => canopy (tick k) (tick i))
    (g := fromPoles i) (F := envelopeRow i) _ _ j
  · intro x hx hx'
    have h := series_left canopy (tick i) (point x hx hx')
    rw [lit_point,envelope_tested.passive.symm,tick_atom,lit_point] at h
    exact h
  · intro x hx hx'
    exact fromPoles_series i ⟨hx.le,hx'⟩

#print axioms top62_eq
end Response.SATModel.Field.Poles
