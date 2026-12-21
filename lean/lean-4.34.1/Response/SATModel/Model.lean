module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
@[expose] public section

/-!
The raw random 3-SAT model. Each ordered slot independently samples a name
and a satisfying bit. Neither repeated names nor repeated clauses are removed.
Averages are over labelled formulas, not over their isomorphism classes.
The empty system is permitted; probabilistic assertions about nonempty
clause lists require `0 < n`.
-/

noncomputable section
namespace Response.SATModel
open scoped BigOperators

abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Fin 3 → Lit n
abbrev Formula (n m : ℕ) := Fin m → Clause n
abbrev Assignment (n : ℕ) := Fin n → Bool

variable {n m : ℕ}

def violations (F : Formula n m) (σ : Assignment n) : ℕ :=
  (Finset.univ.filter fun i => ∀ j : Fin 3, σ (F i j).1 ≠ (F i j).2).card

def opt (F : Formula n m) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (violations F)

def satisfiable (F : Formula n m) : Prop :=
  ∃ σ : Assignment n, ∀ i, ∃ j, σ (F i j).1 = (F i j).2

def fixedMean (n m : ℕ) : ℝ := 𝔼 F : Formula n m, (opt F : ℝ)

def fixedSat (n m : ℕ) : ℝ :=
  𝔼 F : Formula n m, if opt F = 0 then (1 : ℝ) else 0

def poissonWeight (d : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-d) * d ^ m / m.factorial

/-- Expected minimum number of unsatisfied clauses, divided by the number of
variables, with a Poisson number of clauses of mean `α * n`. -/
def energy (n : ℕ) (α : ℝ) : ℝ :=
  (∑' m, poissonWeight (α * n) m * fixedMean n m) / n

theorem opt_le (F : Formula n m) (σ : Assignment n) :
    opt F ≤ violations F σ :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_opt (F : Formula n m) : ∃ σ, opt F = violations F σ := by
  obtain ⟨σ, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (violations F)
  exact ⟨σ, h⟩

theorem opt_le_m (F : Formula n m) : opt F ≤ m :=
  (opt_le F (fun _ => false)).trans (by
    unfold violations
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m))

theorem violations_zero_iff (F : Formula n m) (σ : Assignment n) :
    violations F σ = 0 ↔ ∀ i, ∃ j, σ (F i j).1 = (F i j).2 := by
  simp [violations, Finset.filter_eq_empty_iff]

theorem opt_eq_zero_iff (F : Formula n m) : opt F = 0 ↔ satisfiable F := by
  constructor
  · obtain ⟨σ, h⟩ := exists_opt F
    intro hz
    exact ⟨σ, (violations_zero_iff F σ).mp (h.symm.trans hz)⟩
  · rintro ⟨σ, hs⟩
    exact Nat.eq_zero_of_le_zero ((opt_le F σ).trans_eq ((violations_zero_iff F σ).mpr hs))

theorem fixedMean_nonneg (n m : ℕ) : 0 ≤ fixedMean n m :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem fixedMean_le (hn : 0 < n) (m : ℕ) : fixedMean n m ≤ m := by
  let : NeZero n := ⟨hn.ne'⟩
  exact Finset.expect_le Finset.univ_nonempty fun F _ => Nat.cast_le.mpr (opt_le_m F)

end Response.SATModel

#print axioms Response.SATModel.opt_eq_zero_iff
#print axioms Response.SATModel.fixedMean_le
