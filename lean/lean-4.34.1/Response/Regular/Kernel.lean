module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section

noncomputable section
open scoped BigOperators
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The one-coordinate compatibility kernel from Warning II (4).
The wildcard is represented by none. -/
def kernel (q p : ℝ) : Option C → Option C → ℝ
  | none, none => q
  | some _, none | none, some _ => q/(1-p)
  | some i, some j => if i = j then 0 else q/(1-p)^2

def pairing (J : Option C → Option C → ℝ) (f g : Option C → ℝ) :=
  ∑ i, ∑ j, J i j * (f i * g j)

def hardSum (f : Option C → ℝ) := ∑ i : C, f (some i)

theorem centered {f g : Option C → ℝ} (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    {q p : ℝ} (hp : 1 - p ≠ 0) :
    pairing (kernel q p) f g =
      q/(1-p)^2 * (p^2 * (hardSum f * hardSum g) - ∑ i : C, f (some i) * g (some i)) := by
  rw [Fintype.sum_option] at hf hg
  have term (i j : C) : kernel q p (some i) (some j) * (f (some i) * g (some j)) =
      q/(1-p)^2 * (f (some i) * g (some j)) -
      (if j = i then q/(1-p)^2 * (f (some i) * g (some j)) else 0) := by
    by_cases e : i = j
    · subst j; simp [kernel]
    · simp [kernel,e,Ne.symm e]
  unfold pairing hardSum
  simp only [Fintype.sum_option, term, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib]
  simp only [kernel, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show f none = -(∑ i : C, f (some i)) by linarith,
      show g none = -(∑ i : C, g (some i)) by linarith]
  field_simp
  ring

omit [DecidableEq C] in
theorem cauchy_hard (f : Option C → ℝ) :
    hardSum f ^ 2 ≤ (Fintype.card C : ℝ) * ∑ i : C, f (some i)^2 := by
  simpa [hardSum] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : C => (1:ℝ)) (fun i => f (some i))

theorem pair_nonpos {f : Option C → ℝ} (hf : ∑ i, f i = 0)
    {q p : ℝ} (hp : 1 - p ≠ 0) (hq : 0 ≤ q) (hs : p^2 * Fintype.card C ≤ 1) :
    pairing (kernel q p) f f ≤ 0 := by
  rw [centered hf hf hp, ← pow_two]
  apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq (sq_nonneg _))
  apply sub_nonpos.mpr
  refine (mul_le_mul_of_nonneg_left (cauchy_hard f) (sq_nonneg p)).trans ?_
  rw [← mul_assoc]
  simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ∑ i : C, f (some i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)

def energy (J δ : Option C → Option C → ℝ) : ℝ :=
  ∑ i, ∑ j, J i j * pairing J (δ i) (δ j)

def col (δ : Option C → Option C → ℝ) (b : C) := fun i => δ i (some b)
def rowSums (δ : Option C → Option C → ℝ) := fun i => hardSum (δ i)

theorem energy_identity {δ : Option C → Option C → ℝ} (hr : ∀ i, ∑ j, δ i j = 0)
    {q p : ℝ} (hp : 1-p ≠ 0) :
    energy (kernel q p) δ = q/(1-p)^2 *
      (p^2 * pairing (kernel q p) (rowSums δ) (rowSums δ) -
        ∑ b : C, pairing (kernel q p) (col δ b) (col δ b)) := by
  unfold energy
  simp only [centered (hr _) (hr _) hp]
  unfold pairing rowSums col
  rw [Finset.sum_comm (f := fun b : C => fun i =>
    ∑ j, kernel q p i j * (δ i (some b) * δ j (some b)))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (f := fun b : C => fun j =>
    kernel q p i j * (δ i (some b) * δ j (some b)))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Finset.mul_sum]
  ring

/-- A hard-block-only upper bound for Warning II (4). -/
theorem energy_upper {δ : Option C → Option C → ℝ} (hr : ∀ i, ∑ j, δ i j = 0)
    (hc : ∀ j, ∑ i, δ i j = 0) {q p : ℝ} (hp : 1-p ≠ 0)
    (hq : 0 ≤ q) (hs : p^2 * Fintype.card C ≤ 1) :
    energy (kernel q p) δ ≤ (q/(1-p)^2)^2 *
      ∑ b : C, ∑ a : C, δ (some a) (some b)^2 := by
  have hsums : ∑ i, rowSums δ i = 0 := by
    unfold rowSums hardSum
    rw [Finset.sum_comm]; simp [hc]
  have hn := pair_nonpos hsums hp hq hs
  have hA := div_nonneg hq (sq_nonneg (1-p))
  rw [energy_identity hr hp, pow_two (q/(1-p)^2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  refine (sub_le_sub (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hn) le_rfl).trans ?_
  rw [zero_sub, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have hcol : ∑ i, col δ b i = 0 := hc _
  rw [centered hcol hcol hp]
  simp only [col, ← pow_two]
  nlinarith [mul_nonneg hA (mul_nonneg (sq_nonneg p) (sq_nonneg (hardSum (col δ b))))]

end Response.Regular
