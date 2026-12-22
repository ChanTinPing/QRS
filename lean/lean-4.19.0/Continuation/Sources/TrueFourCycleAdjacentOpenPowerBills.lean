module

-- Source-only: numerical scale of the exact passive, trim and signed-Gram bills.
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter
open scoped Topology
noncomputable section

private theorem adjacent_sqrt_rpow (n a : ℝ) (hn : 0≤n) :
    Real.sqrt (n^a)=n^(a/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn]
  congr 1
  ring

/-- Two true passive replacements can be priced at the common prefix
density without confusing it with the terminal forecast. `D=n*p²`
is the live prefix codegree scale, while c≤C/√n is the terminal center. -/
theorem adjacent_open_target_scale
    {n D p c γ C : ℝ} (hn : 1≤n) (hp : 0≤p) (hD : 0<D) (hDp : D=n*p^2)
    (hC : 0≤C) (hcC : c≤C/Real.sqrt n)
    (hLower : n^(2*γ)≤D) (hUpper : D≤n^(1-2*γ)) :
    n*p*(D⁻¹+c)≤(1+C)*n^(1/2-γ) := by
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hS : 0<Real.sqrt n := Real.sqrt_pos.2 hn0
  have hR : 0<Real.sqrt D := Real.sqrt_pos.2 hD
  have hProd : n*p=Real.sqrt n*Real.sqrt D := by
    rw [hDp,Real.sqrt_mul hn0.le,Real.sqrt_sq_eq_abs,abs_of_nonneg hp,←mul_assoc,
      Real.mul_self_sqrt hn0.le]
  have hD₂ : (Real.sqrt D)^2=D := Real.sq_sqrt hD.le
  have hDlow : n^γ≤Real.sqrt D := by
    have h := Real.sqrt_le_sqrt hLower
    rw [adjacent_sqrt_rpow _ _ hn0.le,show (2*γ)/2=γ by ring] at h
    exact h
  have hDhigh : Real.sqrt D≤n^(1/2-γ) := by
    have h := Real.sqrt_le_sqrt hUpper
    rw [adjacent_sqrt_rpow _ _ hn0.le,show (1-2*γ)/2=1/2-γ by ring] at h
    exact h
  have hOne : (n*p)*D⁻¹≤n^(1/2-γ) := by
    calc
      (n*p)*D⁻¹=(Real.sqrt n*Real.sqrt D)*((Real.sqrt D)^2)⁻¹ := by rw [hProd,hD₂]
      _=Real.sqrt n / Real.sqrt D := by
        field_simp [hR.ne']
      _≤Real.sqrt n / n^γ := div_le_div_of_nonneg_left hS.le (Real.rpow_pos_of_pos hn0 _) hDlow
      _=n^(1/2-γ) := by rw [Real.sqrt_eq_rpow,Real.rpow_sub hn0]
  have hTwo : (n*p)*c≤C*n^(1/2-γ) := by
    calc
      (n*p)*c≤(n*p)*(C/Real.sqrt n) := mul_le_mul_of_nonneg_left hcC (mul_nonneg hn0.le hp)
      _=C*Real.sqrt D := by rw [hProd]; field_simp [hS.ne']
      _≤C*n^(1/2-γ) := mul_le_mul_of_nonneg_left hDhigh hC
  rw [mul_add]
  exact (add_le_add hOne hTwo).trans_eq (by ring)

/-- Explicit power accounting holding for any positive stochastic
realization in the common-cut good event. `G` is already the sum of
Gram, anchor-repeat, and occupied-fourth-label losses; it is not just
one of them. `ε` is the relative lifetime trim error, not a true
marginal error. -/
theorem adjacent_open_three_bills_power
    {n D d κ γ ζ ρ β : ℝ} (hn : 1≤n) (hD : 0<D)
    {P L C G ε S : ℝ} (hP : 0≤P ∧ P≤n^β) (hL : 0≤L ∧ L≤n^(1+κ))
    (hC : 0≤C) (hG : 0≤G ∧ G≤n^(-ρ)) (hε : 0≤ε ∧ ε≤n^(-ζ)/Real.sqrt D)
    (hS : 0≤S ∧ S≤n^(3/2:ℝ)*Real.sqrt D)
    (hInv : D⁻¹≤n^(-d) / Real.sqrt D) :
    P*((1+C)*n^(1/2-γ)*L + S*(D⁻¹+ε)+G*n^(3/2:ℝ)) ≤
      (1+C)*n^(3/2-(γ-κ-β)) + n^(3/2-(d-β)) +
      n^(3/2-(ζ-β)) + n^(3/2-(ρ-β)) := by
  have hn0 : 0<n := zero_lt_one.trans_le hn
  have hD0 : 0<Real.sqrt D := Real.sqrt_pos.2 hD
  have hSInv : S*D⁻¹≤n^(3/2-d) := by
    calc
      _≤(n^(3/2:ℝ)*Real.sqrt D)*(n^(-d)/Real.sqrt D) :=
        mul_le_mul hS.2 hInv (by positivity) (by positivity)
      _=n^(3/2-d) := by
        rw [show (n^(3/2:ℝ)*Real.sqrt D)*(n^(-d)/Real.sqrt D)=n^(3/2:ℝ)*n^(-d) by field_simp [hD0.ne'],
          ←Real.rpow_add hn0]
        congr 1
  have hSEps : S*ε≤n^(3/2-ζ) := by
    calc
      _≤(n^(3/2:ℝ)*Real.sqrt D)*(n^(-ζ)/Real.sqrt D) :=
        mul_le_mul hS.2 hε.2 hε.1 (by positivity)
      _=n^(3/2-ζ) := by
        rw [show (n^(3/2:ℝ)*Real.sqrt D)*(n^(-ζ)/Real.sqrt D)=n^(3/2:ℝ)*n^(-ζ) by field_simp [hD0.ne'],
          ←Real.rpow_add hn0]
        congr 1
  have hL₀ := hL.1
  have hPassive : P*((1+C)*n^(1/2-γ)*L)≤(1+C)*n^(3/2-(γ-κ-β)) := by
    calc
      _≤n^β*((1+C)*n^(1/2-γ)*n^(1+κ)) :=
        mul_le_mul hP.2 (mul_le_mul_of_nonneg_left hL.2 (by positivity)) (by positivity) (by positivity)
      _=(1+C)*(n^β*n^(1/2-γ)*n^(1+κ)) := by ring
      _=_ := by rw [←Real.rpow_add hn0,←Real.rpow_add hn0]; congr 2; ring
  have hp (a : ℝ) : n^β*n^(3/2-a)=n^(3/2-(a-β)) := by
    rw [←Real.rpow_add hn0]
    congr 1
    ring
  have hT₁ := mul_le_mul hP.2 hSInv (mul_nonneg hS.1 (by positivity))
    (Real.rpow_nonneg hn0.le β)
  rw [hp] at hT₁
  have hT₂ := mul_le_mul hP.2 hSEps (mul_nonneg hS.1 hε.1)
    (Real.rpow_nonneg hn0.le β)
  rw [hp] at hT₂
  have hT₃ : P*(G*n^(3/2:ℝ))≤n^(3/2-(ρ-β)) := by
    have h := mul_le_mul hP.2
      (mul_le_mul_of_nonneg_right hG.2 (Real.rpow_nonneg hn0.le (3/2)))
      (mul_nonneg hG.1 (Real.rpow_nonneg hn0.le (3/2)))
      (Real.rpow_nonneg hn0.le β)
    rw [←Real.rpow_add hn0,show -ρ+(3/2:ℝ)=3/2-ρ by ring,hp] at h
    exact h
  rw [mul_add S D⁻¹ ε]
  simp only [mul_add]
  linarith only [hPassive,hT₁,hT₂,hT₃]

#print axioms adjacent_open_target_scale
#print axioms adjacent_open_three_bills_power
end
end JSP960.TrueFourCycle
