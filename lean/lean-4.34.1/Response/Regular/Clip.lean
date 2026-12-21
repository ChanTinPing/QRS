module

public import Response.Regular.Sparse
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {Ω : Type*} [Fintype Ω]

def clipWeight (L p q : ℝ) (b : Bool) : ℝ :=
  if b then 2*p+2*q else 2*p/L + 4*exp L*q

theorem clip_dom {L p q : ℝ} (hl : 2 ≤ L) (hp : 0 ≤ p) (hq : 0 < q) (b : Bool) :
    0 ≤ clipWeight L p q b ∧ (p-q)^2 ≤ clipWeight L p q b * cost p q := by
  have h : 0 < L := by linarith
  cases b
  · exact ⟨show 0 ≤ 2*p/L + 4*exp L*q by positivity,density_cost hp hq hl⟩
  · exact ⟨show 0 ≤ 2*p+2*q by positivity,local_cost hp hq⟩

def pairFactorial (x y : ℝ) := x*(x-1)+y*(y-1)

theorem clip_point {L p q x y d z : ℝ} (hl : 2 ≤ L) (hp : 0 ≤ p) (hq : 0 < q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ pairFactorial x y) (b : Bool)
    (bound : d^2*z^2 ≤ if b then (x+y)^2 else x*y) :
    d^2*(clipWeight L p q b*z^2) ≤
      8*(p+q)*((if b then 1 else 0)+pairFactorial x y) +
      1/L*(p*(pairFactorial x y+x+y)) + 4*exp L*(q*(x*y)) := by
  have h : 0 < L := by linarith
  have t := mul_le_mul_of_nonneg_left bound (clip_dom hl hp hq b).1
  cases b
  · simp only [clipWeight,Bool.false_eq_true,↓reduceIte,zero_add] at t ⊢
    have r : 2*(x*y) ≤ pairFactorial x y+x+y := by unfold pairFactorial; nlinarith [sq_nonneg (x-y)]
    have u := mul_le_mul_of_nonneg_left r (show 0 ≤ p/L by positivity)
    have k : 0 ≤ 8*(p+q)*pairFactorial x y := by positivity
    simp only [div_eq_mul_inv] at t u ⊢
    linarith only [t,u,k]
  · simp only [clipWeight,↓reduceIte] at t ⊢
    have k : (x+y)^2 ≤ 4*(1+pairFactorial x y) := by
      unfold pairFactorial
      linarith [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (x-y)]
    have u := mul_le_mul_of_nonneg_left k (show 0 ≤ 2*p+2*q by positivity)
    have v : 0 ≤ 1/L*(p*(pairFactorial x y+x+y)) + 4*exp L*(q*(x*y)) := by positivity
    linarith only [t,u,v]

/-- The weighted moment for a displacement coordinate. Only the first
two factorial moments and a product-law cross moment are needed. -/
theorem clip_sum (p q x y z : Ω → ℝ) (b : Ω → Bool) {L d A M N : ℝ}
    (hl : 2 ≤ L) (hd : 0 < d) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hf : ∀ i, 0 ≤ pairFactorial (x i) (y i))
    (bound : ∀ i, d^2*(z i)^2 ≤ if b i then (x i+y i)^2 else x i*y i)
    (slice : (∑ i, (p i+q i)*(if b i then 1 else 0)) ≤ A)
    (first : (∑ i, p i*(x i+y i)) ≤ 2*M)
    (pair : (∑ i, q i*(x i*y i)) ≤ M^2)
    (fact : (∑ i, p i*pairFactorial (x i) (y i)) ≤ 2*N)
    (fact' : (∑ i, q i*pairFactorial (x i) (y i)) ≤ 2*N) :
    (∑ i, clipWeight L (p i) (q i) (b i)*(z i)^2) ≤
      (8*(A+4*N) + 2/L*(N+M) + 4*exp L*M^2) / d^2 := by
  have row (i) : d^2*(clipWeight L (p i) (q i) (b i)*(z i)^2) ≤
      8*((p i+q i)*(if b i then 1 else 0)+p i*pairFactorial (x i) (y i)+q i*pairFactorial (x i) (y i)) +
      1/L*(p i*pairFactorial (x i) (y i) + p i*(x i+y i)) + 4*exp L*(q i*(x i*y i)) := by
    linarith only [clip_point hl (hp i) (hq i) (hx i) (hy i) (hf i) (b i) (bound i)]
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at g
  apply (le_div_iff₀ (by positivity : 0 < d^2)).mpr
  have h : 0 < L := by linarith
  have a := mul_le_mul_of_nonneg_left (add_le_add fact first) (show 0 ≤ 1/L by positivity)
  have c := mul_le_mul_of_nonneg_left pair (show 0 ≤ 4*exp L by positivity)
  simp only [div_eq_mul_inv] at g a ⊢
  linarith only [g,slice,fact,fact',a,c]

end Response.Regular
