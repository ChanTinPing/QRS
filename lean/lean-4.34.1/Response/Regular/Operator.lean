module

public import Response.Regular.FromCycles
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Prod.Lex
@[expose] public section

open Matrix
noncomputable section
namespace Response.Regular

variable {I : Type*} [Fintype I] [LinearOrder I]

theorem triangular_powers (M : Matrix I I ℝ) (h : IsUpperTriangular M) (i : I) (n : ℕ) :
    (M^n) i i = M i i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih,pow_succ]
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with e|e
      · rw [h.pow n (show id j < id i from e), zero_mul]
      · rw [h (show id i < id j from e),mul_zero]
    · simp

theorem pair_matrix_det (M : Matrix I I ℝ) (h : IsUpperTriangular M) (D : ℝ) :
    (1 - D • kroneckerMap (· * ·) M M).det = pairDet D (fun i => M i i) := by
  let T := 1 - D • kroneckerMap (· * ·) M M
  have tri : IsUpperTriangular (reindex toLex toLex T) := by
    intro i j
    obtain ⟨a,rfl⟩ := toLex.surjective i
    obtain ⟨b,rfl⟩ := toLex.surjective j
    intro lt
    have ne : a ≠ b := fun eq => lt.ne (congrArg toLex eq.symm)
    change T a b = 0
    simp only [T, Matrix.sub_apply,Matrix.one_apply,ite_eq_right ne,Matrix.smul_apply,
      Matrix.kroneckerMap_apply,smul_eq_mul]
    rcases Prod.Lex.toLex_lt_toLex.mp lt with e|⟨_,e⟩
    · rw [h (show id b.1 < id a.1 from e)]; ring
    · rw [h (show id b.2 < id a.2 from e)]; ring
  change T.det = _
  rw [← Matrix.det_reindex_self toLex T, Matrix.det_of_isUpperTriangular tri, ← Equiv.prod_comp toLex]
  rw [Fintype.prod_prod_type]
  simp [T,pairDet,mul_assoc]

theorem operator_series (M : Matrix I I ℝ) (h : IsUpperTriangular M) (D : ℝ)
    (hp : ∀ i j, |D*M i i*M j j| < 1) :
    HasSum (fun n => cycleRate D n * (M^(n+1)).trace ^ 2)
      (-Real.log (1-D • kroneckerMap (· * ·) M M).det/2) := by
  rw [pair_matrix_det M h D]
  refine (trace_series D (fun i => M i i) hp).congr_fun ?_
  intro n
  simp [trace,traceExcess,triangular_powers M h]


theorem one_matrix_det (M : Matrix I I ℝ) (h : IsUpperTriangular M) (D : ℝ) :
    (1-D • M).det = ∏ i, (1-D*M i i) := by
  have tri : IsUpperTriangular (1-D • M) := by
    intro i j lt
    have ne : i ≠ j := (show j < i from lt).ne.symm
    simp [ne,h lt]
  rw [Matrix.det_of_isUpperTriangular tri]
  simp

/-- Both factors stay positive along the entire interpolation in Marked
Pairings §4. No lower bound on an individual negative mode is used. -/
theorem path_dets (M : Matrix I I ℝ) (h : IsUpperTriangular M) (D : ℝ)
    (single : ∀ i, D*M i i < 1) (pair : ∀ i j, |D*M i i*M j j| < 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < (1-(t*D) • M).det ∧ 0 < (1-(t*D) • kroneckerMap (· * ·) M M).det := by
  have step (z : ℝ) (hz : z < 1) : 0 < 1-t*z := by
    rcases ht.eq_or_lt with eq|p
    · simp [← eq]
    · nlinarith
  rw [one_matrix_det M h,pair_matrix_det M h]
  constructor
  · apply Finset.prod_pos
    intro i _
    rw [mul_assoc]
    exact step _ (single i)
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    rw [mul_assoc t, mul_assoc t]
    exact step _ ((le_abs_self _).trans_lt (pair i j))


open Filter Real SimpleGraph

theorem trace_word (M : Matrix I I ℝ) (h : M.IsUpperTriangular) (n : ℕ) :
    (M^(n+1)).trace = traceExcess (fun i => M i i) n := by
  simp [trace, traceExcess,triangular_powers M h]

/-- The conditional positive-side theorem with a real triangular
representation of the nonconstant port operator. -/
theorem from_operator (d k : ℕ) (hd : 3 ≤ d)
    (M : Matrix I I ℝ) (tri : M.IsUpperTriangular)
    (b : ℕ → ℝ) (A B : ℝ)
    (Y : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (X : (m n : ℕ) → SimpleGraph (Fin n) → Fin m → ℕ)
    (pos : ∀ n G, 0 ≤ Y n G)
    (sound : ∀ n G, G ∈ sample d n → Y n G ≠ 0 →
      ∃ W : Fin n → Fin n → Option (Fin k), Valid G W ∧ (residual G W).IsAcyclic) :
    let D := (d:ℝ)-1
    let P := (1-D • M).det
    let P₂ := (1-D • kroneckerMap (· * ·) M M).det
    let a := fun j : ℕ => 1 + (M^(j+1)).trace
    let u := fun j => a j - b j
    let S := Finset.range 2
    let p₀ := exp (-(∑ j ∈ S, cycleRate D j))
    let c₁ := (√P)⁻¹ * exp (-A) * exp (-(∑ j ∈ S, cycleRate D j*u j))
    let c₂ := (√(P^2*P₂))⁻¹ * exp (-B) * exp (-(∑ j ∈ S, cycleRate D j*u j^2))
    (∀ i, D*M i i < 1) →
    (∀ i j, |D*M i i*M j j| < 1) →
    HasSum (fun i => cycleRate D i * b i) A →
    HasSum (fun i => cycleRate D i * (2*a i*b i-b i^2)) B →
    (∀ i : ℕ, 0 < u (i+2)) →
    (∀ m, FactorialLimits (uniform d) (X m)
      (fun i => cycleRate D (i.val+2)) (admissible d)) →
    (∀ m, FactorialLimits (fun n G => uniform d n G * Y n G) (X m)
      (fun i => cycleRate D (i.val+2) * u (i.val+2)) (admissible d)) →
    (∀ z > c₂*p₀/c₁^2, ∀ᶠ n in admissible d, second (uniform d n) (Y n) < z) →
    Tendsto (cdf d k) (admissible d) (nhds 1) := by
  intro D P P₂ a u S p₀ c₁ c₂ single pair hA hB hcycle base bias upper
  have hp : 0 < P := by
    simpa [P] using (path_dets M tri D single pair (t:=1) zero_le_one le_rfl).1
  have big : 2 ≤ D := by
    unfold D
    linarith [show (3:ℝ) ≤ d by exact_mod_cast hd]
  simp only [c₁,c₂,p₀,S,u,a,P₂,pair_matrix_det M tri,trace_word M tri] at hB hcycle bias upper
  exact from_cycles d k big (fun i => M i i) pair b hp hA hB hcycle Y X pos sound base bias upper

end Response.Regular
