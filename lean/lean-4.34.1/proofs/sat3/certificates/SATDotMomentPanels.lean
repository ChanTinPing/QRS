module

public import Response.SAT.Arm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! Algebraic tangent and bilinear cell transfers used in the SAT
posterior-moment certificates. The arithmetic tables are separate. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Real Finset

/-- Lower tangent to (1-√(1-qp))²/2. Remains true at the outer endpoint p=1. -/
theorem square_root_tangent {q p m : ℝ} (hp : 0 ≤ 1-q*p) (hm : 0 < 1-q*m) :
    (1-√(1-q*m))^2/2 + (p-m)*(q/2)*(1/√(1-q*m)-1) ≤
      (1-√(1-q*p))^2/2 := by
  set t := √(1-q*m) with ht
  set u := √(1-q*p) with hu
  have htp : 0 < t := sqrt_pos.mpr hm
  have ht2 : t^2 = 1-q*m := sq_sqrt hm.le
  have hu2 : u^2 = 1-q*p := sq_sqrt hp
  have h₀ : (1-u)^2/2 - ((1-t)^2/2+(p-m)*(q/2)*(1/t-1)) =
      (t-u)^2/(2*t) := by
    have e : (p-m)*q = t^2-u^2 := by rw [ht2,hu2]; ring
    rw [show (p-m)*(q/2) = (t^2-u^2)/2 by linear_combination e/2]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h₀]
  positivity

/-- Lower tangent to the inverse square root of affine survival. -/
theorem inverse_root_tangent {y x m : ℝ} (hx : 0 < 1-y*x) (hm : 0 < 1-y*m) :
    1/√(1-y*m) + (x-m) * (y/(2*(√(1-y*m))^3)) ≤ 1/√(1-y*x) := by
  set t := √(1-y*m) with ht
  set u := √(1-y*x) with hu
  have htp : 0 < t := sqrt_pos.mpr hm
  have hup : 0 < u := sqrt_pos.mpr hx
  have ht2 : t^2 = 1-y*m := sq_sqrt hm.le
  have hu2 : u^2 = 1-y*x := sq_sqrt hx.le
  have e : (x-m)*y = t^2-u^2 := by rw [ht2,hu2]; ring
  have h₀ : 1/u - (1/t+(x-m)*(y/(2*t^3))) =
      (u-t)^2*(u+2*t)/(2*t^3*u) := by
    rw [show (x-m)*(y/(2*t^3)) = (t^2-u^2)/(2*t^3) by
      rw [← mul_div_assoc,e]]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h₀]
  positivity

variable {ι : Type} [Fintype ι]

/-- From four corners of a rectangle and separately affine endpoint
bounds to its full same-slope dual inequality. -/
theorem dual_cell {a b c d F D X P E ℓ B : ℝ}
    {A₀ A₁ U₀ U₁ p₀ p₁ x₀ x₁ : ℝ}
    {L₀ L₁ R₀ R₁ G H : ι → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : a+b=1) (hp : c+d=1) (hB : 0 ≤ B)
    (hX : X = a*x₀+b*x₁) (hP : P = c*p₀+d*p₁)
    (hF : F ≤ c*A₀+d*A₁) (hD : a*U₀+b*U₁ ≤ D)
    (hG : ∀ i, 0 ≤ a*L₀ i+b*L₁ i ∧ a*L₀ i+b*L₁ i ≤ G i)
    (hH : ∀ i, 0 ≤ c*R₀ i+d*R₁ i ∧ c*R₀ i+d*R₁ i ≤ H i)
    (h00 : A₀-B*(∑ i,L₀ i*R₀ i) ≤ U₀+ℓ*(p₀-x₀)+E)
    (h01 : A₁-B*(∑ i,L₀ i*R₁ i) ≤ U₀+ℓ*(p₁-x₀)+E)
    (h10 : A₀-B*(∑ i,L₁ i*R₀ i) ≤ U₁+ℓ*(p₀-x₁)+E)
    (h11 : A₁-B*(∑ i,L₁ i*R₁ i) ≤ U₁+ℓ*(p₁-x₁)+E) :
    F-B*(∑ i,G i*H i) ≤ D+ℓ*(P-X)+E := by
  have hM := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul (hG i).2 (hH i).2 (hH i).1 ((hG i).1.trans (hG i).2)
  have hM' := mul_le_mul_of_nonneg_left hM hB
  have he : (∑ i, (a*L₀ i+b*L₁ i)*(c*R₀ i+d*R₁ i)) =
      a*c*(∑ i,L₀ i*R₀ i) + a*d*(∑ i,L₀ i*R₁ i) +
      b*c*(∑ i,L₁ i*R₀ i) + b*d*(∑ i,L₁ i*R₁ i) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he] at hM'
  rw [hX,hP]
  have h₀ := mul_le_mul_of_nonneg_left h00 (mul_nonneg ha hc)
  have h₁ := mul_le_mul_of_nonneg_left h01 (mul_nonneg ha hd)
  have h₂ := mul_le_mul_of_nonneg_left h10 (mul_nonneg hb hc)
  have h₃ := mul_le_mul_of_nonneg_left h11 (mul_nonneg hb hd)
  have h₄ : a*c*(U₀+ℓ*(p₀-x₀)+E) + a*d*(U₀+ℓ*(p₁-x₀)+E) +
      b*c*(U₁+ℓ*(p₀-x₁)+E) + b*d*(U₁+ℓ*(p₁-x₁)+E) =
      a*U₀+b*U₁+ℓ*(c*p₀+d*p₁-(a*x₀+b*x₁))+E := by
    calc
      _ = a*(c+d)*(U₀-ℓ*x₀)+b*(c+d)*(U₁-ℓ*x₁)+(a+b)*ℓ*(c*p₀+d*p₁)+(a+b)*(c+d)*E := by ring
      _ = _ := by rw [hx,hp]; ring
  have h₅ : a*c*A₀ + a*d*A₁ + b*c*A₀ + b*d*A₁ = c*A₀+d*A₁ := by
    linear_combination (c*A₀+d*A₁)*hx
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,hF,hD,hM']

#print axioms square_root_tangent
#print axioms inverse_root_tangent
#print axioms dual_cell
end Response.SATSign.DotMoment
