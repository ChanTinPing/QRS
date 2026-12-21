module

public import Response.Regular.Boundary
public import Response.Regular.Operator
@[expose] public section

open Matrix Filter Real SimpleGraph
noncomputable section
namespace Response.Regular

/-- Operator and moment data required on the positive side. The count
is normalized, and its support must carry a sound forest witness. -/
def MomentData (d k : ℕ) : Prop :=
  ∃ (s : ℕ) (M : Matrix (Fin s) (Fin s) ℝ) (b : ℕ → ℝ) (A B : ℝ)
    (Y : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (X : (m n : ℕ) → SimpleGraph (Fin n) → Fin m → ℕ),
    let D := (d:ℝ)-1
    let P := (1-D • M).det
    let P₂ := (1-D • kroneckerMap (· * ·) M M).det
    let a := fun j : ℕ => 1 + (M^(j+1)).trace
    let u := fun j => a j - b j
    let S := Finset.range 2
    let p₀ := exp (-(∑ j ∈ S, cycleRate D j))
    let c₁ := (√P)⁻¹ * exp (-A) * exp (-(∑ j ∈ S, cycleRate D j*u j))
    let c₂ := (√(P^2*P₂))⁻¹ * exp (-B) * exp (-(∑ j ∈ S, cycleRate D j*u j^2))
    M.IsUpperTriangular ∧
    (∀ n G, 0 ≤ Y n G) ∧
    (∀ n G, G ∈ sample d n → Y n G ≠ 0 →
      ∃ W : Fin n → Fin n → Option (Fin k), Valid G W ∧ (residual G W).IsAcyclic) ∧
    (∀ i, D*M i i < 1) ∧
    (∀ i j, |D*M i i*M j j| < 1) ∧
    HasSum (fun i => cycleRate D i * b i) A ∧
    HasSum (fun i => cycleRate D i * (2*a i*b i-b i^2)) B ∧
    (∀ i : ℕ, 0 < u (i+2)) ∧
    (∀ m, FactorialLimits (uniform d) (X m)
      (fun i => cycleRate D (i.val+2)) (admissible d)) ∧
    (∀ m, FactorialLimits (fun n G => uniform d n G * Y n G) (X m)
      (fun i => cycleRate D (i.val+2) * u (i.val+2)) (admissible d)) ∧
    (∀ z > c₂*p₀/c₁^2, ∀ᶠ n in admissible d, second (uniform d n) (Y n) < z)

theorem lower_from_moments {d k : ℕ} (hd : 3 ≤ d) (h : MomentData d k) :
    Tendsto (cdf d k) (admissible d) (nhds 1) := by
  obtain ⟨s,M,b,A,B,Y,X,tri,pos,sound,single,pair,hA,hB,hcycle,base,bias,upper⟩ := h
  exact from_operator d k hd M tri b A B Y X pos sound single pair hA hB hcycle base bias upper

/-- Comparison inputs for the fixed-slack bounds and the negative side.
No assumptions about the limiting chromatic number occur here. -/
def OuterEstimates : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
    (29/20 ≤ deficit k d → Tendsto (cdf d k) (admissible d) (nhds 1)) ∧
    (deficit k d ≤ 11/20 → Tendsto (cdf d k) (admissible d) (nhds 0)) ∧
    (d = locator k → ∀ p, warningRoot k d p → warningRate k d p < 0 →
      Tendsto (cdf d k) (admissible d) (nhds 0))

def InnerEstimates : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d → d = locator k → ∀ p, warningRoot k d p →
    0 < warningRate k d p → 1-1700*(log k/k) ≤ deficit k d →
    deficit k d ≤ 31/20 → MomentData d k

theorem sides_from_estimates (outer : OuterEstimates) (inner : InnerEstimates) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, 3 ≤ d →
      (d < locator k ∨ d = locator k ∧ positiveAt k →
        Tendsto (cdf d k) (admissible d) (nhds 1)) ∧
      (locator k < d ∨ d = locator k ∧ ¬positiveAt k →
        Tendsto (cdf d k) (admissible d) (nhds 0)) := by
  filter_upwards [outer,inner,boundary_certificate,eventually_ge_atTop 3] with k u v w hk
  intro d hd
  obtain ⟨yes,no,neg⟩ := u d hd
  obtain ⟨l,h,g⟩ := w d hd
  constructor
  · rintro (below|⟨edge,pos⟩)
    · exact yes (l below)
    · obtain ⟨_,upper,_,err⟩ := g edge
      subst d
      obtain ⟨p,r,s⟩ := pos
      have t := (rate_sign hk r).1.mp s
      refine lower_from_moments hd (v _ hd rfl p r t ?_ upper)
      linarith only [(abs_le.mp (err p r)).2,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) t.le]
  · rintro (above|⟨edge,notpos⟩)
    · exact no (h above)
    · obtain ⟨_,_,⟨p,r,_⟩,_⟩ := g edge
      subst d
      have q := r.2.2.2.lt_or_gt.resolve_right (fun b => notpos ⟨p,r,b⟩)
      exact neg rfl _ r ((rate_sign hk r).2.mp q)

end Response.Regular
