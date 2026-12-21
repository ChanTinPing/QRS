module

public import Response.SAT.Sample
@[expose] public section

open MeasureTheory Finset
namespace Response.SAT.Blind

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A relative estimate known only on positive finite mixtures remains
valid on an arbitrary mixing law. No quadratic bound on signed vectors
and no domination by an integrable kernel diagonal is required. -/
theorem mixture_bound {B K : X→X→ℝ} {Valid : X→Prop} {ε : ℝ}
    (hv : ∀ᵐ x ∂μ,Valid x)
    (hB : ∀ x y,B x y=B y x) (hK : ∀ x y,K x y=K y x)
    (hmB : Measurable (fun p:X×X=>B p.1 p.2))
    (hmK : Measurable (fun p:X×X=>K p.1 p.2))
    (hiB : Integrable (fun p:X×X=>B p.1 p.2) (μ.prod μ))
    (hiK : Integrable (fun p:X×X=>K p.1 p.2) (μ.prod μ))
    (h : ∀ (n : ℕ) (x : Fin n→X), (∀ i,Valid (x i))→
      ∀ c : Fin n→ℝ,(∀ i,0≤c i)→
      |∑ i,∑ j,c i*c j*K (x i) (x j)|≤ε*(∑ i,∑ j,c i*c j*B (x i) (x j))) :
    |∫ p:X×X,K p.1 p.2 ∂(μ.prod μ)|≤ε*(∫ p:X×X,B p.1 p.2 ∂(μ.prod μ)) := by
  have h₁ := Reflection.sample_nonneg (K:=fun x y=>ε*B x y-K x y) hv
    (fun x y=>by rw [hB x y,hK x y]) ((hmB.const_mul ε).sub hmK)
    ((hiB.const_mul ε).sub hiK) ?_
  have h₂ := Reflection.sample_nonneg (K:=fun x y=>ε*B x y+K x y) hv
    (fun x y=>by rw [hB x y,hK x y]) ((hmB.const_mul ε).add hmK)
    ((hiB.const_mul ε).add hiK) ?_
  · rw [integral_sub (hiB.const_mul ε) hiK,integral_const_mul] at h₁
    rw [integral_add (hiB.const_mul ε) hiK,integral_const_mul] at h₂
    exact abs_le.2 ⟨by linarith only [h₂],by linarith only [h₁]⟩
  · intro n x hx c hc
    have H := (abs_le.1 (h n x hx c hc)).1
    change 0≤∑ i,∑ j,c i*c j*(ε*B (x i) (x j)+K (x i) (x j))
    simp only [mul_add,sum_add_distrib]
    have hEq : (∑ i,∑ j,c i*c j*(ε*B (x i) (x j)))=
        ε*(∑ i,∑ j,c i*c j*B (x i) (x j)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
    rw [hEq]
    linarith only [H]
  · intro n x hx c hc
    have H := (abs_le.1 (h n x hx c hc)).2
    change 0≤∑ i,∑ j,c i*c j*(ε*B (x i) (x j)-K (x i) (x j))
    simp only [mul_sub,sum_sub_distrib]
    have hEq : (∑ i,∑ j,c i*c j*(ε*B (x i) (x j)))=
        ε*(∑ i,∑ j,c i*c j*B (x i) (x j)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
    rw [hEq]
    exact sub_nonneg.2 H

#print axioms mixture_bound
end Response.SAT.Blind
