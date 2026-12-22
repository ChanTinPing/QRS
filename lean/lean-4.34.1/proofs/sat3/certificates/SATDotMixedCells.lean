module

public import SATDotMomentCurves
@[expose] public section

/-! The same physical bilinear rectangle now admits arbitrary mixed
power readouts with a nonpositive quadratic mass price. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Finset

variable {ι : Type} [Fintype ι]

/-- Reuse the already verified single-axis cell after averaging the first
axis while preserving its actual cross-factor and shared slope. -/
theorem mixed_dual_cell {u v w z F D X P E ℓ B : ℝ}
    {F₀₀ F₀₁ F₁₀ F₁₁ U₀ U₁ p₀ p₁ x₀ x₁ : ℝ}
    {L₀ L₁ R₀ R₁ G H : ι → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hx : u+v=1) (hp : w+z=1) (hB : 0 ≤ B)
    (hX : X = u*x₀+v*x₁) (hP : P = w*p₀+z*p₁)
    (hF : F ≤ w*(u*F₀₀+v*F₁₀)+z*(u*F₀₁+v*F₁₁)) (hD : u*U₀+v*U₁ ≤ D)
    (hG : ∀ i, 0 ≤ u*L₀ i+v*L₁ i ∧ u*L₀ i+v*L₁ i ≤ G i)
    (hH : ∀ i, 0 ≤ w*R₀ i+z*R₁ i ∧ w*R₀ i+z*R₁ i ≤ H i)
    (h00 : F₀₀-B*(∑ i,L₀ i*R₀ i) ≤ U₀+ℓ*(p₀-x₀)+E)
    (h01 : F₀₁-B*(∑ i,L₀ i*R₁ i) ≤ U₀+ℓ*(p₁-x₀)+E)
    (h10 : F₁₀-B*(∑ i,L₁ i*R₀ i) ≤ U₁+ℓ*(p₀-x₁)+E)
    (h11 : F₁₁-B*(∑ i,L₁ i*R₁ i) ≤ U₁+ℓ*(p₁-x₁)+E) :
    F-B*(∑ i,G i*H i) ≤ D+ℓ*(P-X)+E := by
  let L (i : ι) := u*L₀ i+v*L₁ i
  have hh (r : ι→ℝ) (a b p : ℝ)
      (h₀ : a-B*(∑ i,L₀ i*r i) ≤ U₀+ℓ*(p-x₀)+E)
      (h₁ : b-B*(∑ i,L₁ i*r i) ≤ U₁+ℓ*(p-x₁)+E) :
      (u*a+v*b)-B*(∑ i,L i*r i) ≤ (u*U₀+v*U₁)+ℓ*(p-X)+E := by
    have he : (∑ i,L i*r i) = u*(∑ i,L₀ i*r i)+v*(∑ i,L₁ i*r i) := by
      simp only [L,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [he,hX]
    linarith only [mul_le_mul_of_nonneg_left h₀ hu,mul_le_mul_of_nonneg_left h₁ hv,
      congrArg (fun y : ℝ => y*(ℓ*p+E)) hx]
  have hc₀ := hh R₀ _ _ _ h00 h10
  have hc₁ := hh R₁ _ _ _ h01 h11
  have hL : ∀ i, 0 ≤ 1*L i+0*L i ∧ 1*L i+0*L i ≤ G i := by simpa only [one_mul,zero_mul,add_zero] using hG
  have hU : 1*(u*U₀+v*U₁)+0*(u*U₀+v*U₁) ≤ D := by simpa only [one_mul,zero_mul,add_zero] using hD
  exact dual_cell (L₀:=L) (L₁:=L) (a:=1) (b:=0) (by norm_num) (by norm_num) hw hz (by norm_num) hp hB
    (show X=1*X+0*X by ring) hP hF hU hL hH hc₀ hc₁ hc₀ hc₁

def paidMonomial (s t : ℕ) (a m x p : ℝ) := p^s*x^t+a*m*(2*p-m)

theorem paidMonomial_chord {s t : ℕ} {A m x p u v w z x₀ x₁ p₀ p₁ : ℝ}
    (hA : A≤0)
    (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hz : 0≤z)
    (hx : u+v=1) (hp : w+z=1)
    (hx₀ : 0≤x₀) (hx₁ : 0≤x₁) (hp₀ : 0≤p₀) (hp₁ : 0≤p₁)
    (hX : x=u*x₀+v*x₁) (hP : p=w*p₀+z*p₁) :
    p^s*x^t + A*p^2 ≤
      w*(u*paidMonomial s t A m x₀ p₀+v*paidMonomial s t A m x₁ p₀)+
      z*(u*paidMonomial s t A m x₀ p₁+v*paidMonomial s t A m x₁ p₁) := by
  have hX₀ : 0≤x := by rw [hX]; positivity
  have hP₀ := (pow_upper_chord hp₀ hp₁ hw hz hp hP s)
  have hX₁ := (pow_upper_chord hx₀ hx₁ hu hv hx hX t)
  have hPch : 0≤w*p₀^s+z*p₁^s := by positivity
  have hh := mul_le_mul hP₀ hX₁ (pow_nonneg hX₀ t) hPch
  have ht := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg (p-m))
  have he : w*(u*paidMonomial s t A m x₀ p₀+v*paidMonomial s t A m x₁ p₀)+
      z*(u*paidMonomial s t A m x₀ p₁+v*paidMonomial s t A m x₁ p₁) =
      (w*p₀^s+z*p₁^s)*(u*x₀^t+v*x₁^t)+A*m*(2*p-m) := by
    unfold paidMonomial
    calc
      _ = (w*p₀^s+z*p₁^s)*(u*x₀^t+v*x₁^t)+A*m*(u+v)*(2*(w*p₀+z*p₁)-m*(w+z)) := by ring
      _ = _ := by rw [hx,hp,←hP]; ring
  rw [he]
  nlinarith only [hh,ht]

#print axioms mixed_dual_cell
#print axioms paidMonomial_chord
end Response.SATSign.DotMoment
