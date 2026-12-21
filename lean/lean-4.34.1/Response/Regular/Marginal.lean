module

public import Response.Regular.Kernel
public import Mathlib.Tactic.Positivity
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Cancellation for a signed marginal. Only the wildcard and (for a
hard conditioning letter) one forbidden colour survive. -/
theorem signed_response {f : Option C → ℝ} (hf : ∑ i, f i = 0)
    {q p : ℝ} (hp : 1-p ≠ 0) (a : Option C) :
    (∑ i, kernel q p a i * f i) =
      match a with
      | none => -(q/(1-p)) * (p*f none)
      | some v => -(q/(1-p)^2) * (p*f none + f (some v)) := by
  rw [Fintype.sum_option] at hf ⊢
  cases a with
  | none =>
    simp only [kernel,← Finset.mul_sum]
    rw [show ∑ i, f (some i) = -f none by linarith]
    field_simp; ring
  | some v =>
    have eq (i) : kernel q p (some v) (some i) * f (some i) =
        q/(1-p)^2*f (some i) - if i=v then q/(1-p)^2*f (some i) else 0 := by
      by_cases e : i=v
      · simp [kernel,e]
      · simp [kernel,e,Ne.symm e]
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    simp only [kernel]
    rw [show ∑ i, f (some i) = -f none by linarith]
    field_simp; ring

omit [Fintype C] in
theorem kernel_limit {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hl : p < 1)
    (a i : Option C) :
    0 ≤ kernel q p a i ∧ kernel q p a i ≤ q/(1-p)^2 := by
  have h := sub_pos.mpr hl
  have h₁ : q/(1-p) ≤ q/(1-p)^2 :=
    div_le_div_of_nonneg_left hq (by positivity) (by nlinarith)
  have h₂ : q ≤ q/(1-p) := (le_div_iff₀ h).mpr (by nlinarith)
  cases a <;> cases i <;> simp only [kernel] <;> try split
  all_goals constructor <;> first | positivity | linarith

theorem signed_response_sq {f : Option C → ℝ} (hf : ∑ i, f i = 0)
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hl : p < 1) (a : Option C) :
    (∑ i, kernel q p a i * f i)^2 ≤
      4 * (q/(1-p)^2)^2 * ∑ i, f i ^ 2 := by
  have h := sub_pos.mpr hl
  have each (i) : f i ^ 2 ≤ ∑ j, f j ^ 2 :=
    Finset.single_le_sum (f:=fun j => f j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have fac : (p*f none)^2 ≤ f none ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [signed_response hf h.ne']
  have nn : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  cases a with
  | none =>
    rw [mul_pow,neg_sq,mul_assoc]
    have h₁ : q/(1-p) ≤ q/(1-p)^2 :=
      div_le_div_of_nonneg_left hq (by positivity) (by nlinarith)
    have b := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2)
      (fac.trans (each none)) (sq_nonneg _) (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg (q/(1-p)^2)) nn]
  | some v =>
    rw [mul_pow,neg_sq,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [each none,each (some v),sq_nonneg (p*f none - f (some v))]) (sq_nonneg _)

/-- The same estimate applies to the transposed signed measure. -/
theorem marginal_bound {D : Option C → Option C → ℝ} (hz : ∀ i, ∑ j, D i j = 0)
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hl : p < 1) (a b : Option C) :
    (∑ i, (∑ j, kernel q p a i * kernel q p b j * D i j)^2) ≤
      4 * (q/(1-p)^2)^4 * ∑ i, ∑ j, D i j ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [mul_pow]
  have h := kernel_limit hq hp hl a i
  have B := mul_le_mul (pow_le_pow_left₀ h.1 h.2 2)
    (signed_response_sq (hz i) hq hp hl b) (sq_nonneg _) (sq_nonneg _)
  exact B.trans_eq (by ring)

theorem joint_bound (D : Option C → Option C → ℝ)
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hl : p < 1) (a b : Option C) :
    (∑ i, ∑ j, (kernel q p a i * kernel q p b j * D i j)^2) ≤
      (q/(1-p)^2)^4 * ∑ i, ∑ j, D i j ^ 2 := by
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := kernel_limit hq hp hl a i
  have k := kernel_limit hq hp hl b j
  rw [mul_pow, show (q/(1-p)^2)^4 = ((q/(1-p)^2)*(q/(1-p)^2))^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg h.1 k.1)
    (mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)) _) (sq_nonneg _)

/-- Dimension-free mass estimate by using both marginal cancellations. -/
theorem mass_bound {D : Option C → Option C → ℝ}
    (hz : ∀ i, ∑ j, D i j = 0) (ht : ∀ j, ∑ i, D i j = 0)
    {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hl : p < 1) (a b : Option C) :
    (∑ i, ∑ j, kernel q p a i * kernel q p b j * D i j)^2 ≤
      16 * (q/(1-p)^2)^4 * ∑ i, ∑ j, D i j ^ 2 := by
  let f := fun i => ∑ j, kernel q p b j * D i j
  have sum : ∑ i, f i = 0 := by
    unfold f
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,ht]
  have inner := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    signed_response_sq (hz i) hq hp hl b
  rw [← Finset.mul_sum] at inner
  have bound := (signed_response_sq sum hq hp hl a).trans
    (mul_le_mul_of_nonneg_left inner (by positivity))
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact bound.trans_eq (by ring)

end Response.Regular
