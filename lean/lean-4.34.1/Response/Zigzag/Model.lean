module

public import Response.ER.Law
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag
open ER (pairs proper)
abbrev Graph (n : ℕ) := ↥(pairs n).powerset
variable {n : ℕ}

instance (n : ℕ) : Nonempty (Graph n) := ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩

theorem identity_colouring (G : Graph n) : ∃ k, proper k G.val := by
  refine ⟨n,id,fun e he => ?_⟩
  exact (mem_filter.mp (mem_powerset.mp G.property he)).2.ne

def chi (G : Graph n) := Nat.find (identity_colouring G)

theorem chi_le (G : Graph n) (k : ℕ) : chi G ≤ k ↔ proper k G.val := by
  refine ⟨fun h => ?_, Nat.find_min' (identity_colouring G)⟩
  obtain ⟨f,hf⟩ := Nat.find_spec (identity_colouring G)
  exact ⟨Fin.castLE h ∘ f, fun e he heq => hf e he (Fin.castLE_injective h heq)⟩

theorem chi_bound (G : Graph n) : chi G ≤ n := by
  apply (chi_le G n).mpr
  exact ⟨id,fun e he => (mem_filter.mp (mem_powerset.mp G.property he)).2.ne⟩

def prob (n : ℕ) (p : ℝ → Prop) : ℝ :=
  ((univ.filter fun G : Graph n => p (chi G)).card:ℝ) / Fintype.card (Graph n)

theorem mono {p q : ℝ → Prop} (h : ∀ x, p x → q x) : prob n p ≤ prob n q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun _ _ => h _))

theorem prob_one (p : ℝ → Prop) (h : ∀ G : Graph n, p (chi G)) : prob n p = 1 := by
  unfold prob
  rw [filter_true_of_mem (fun G _ => h G),card_univ,div_self (by positivity)]

theorem complement (n : ℕ) (p : ℝ → Prop) :
    prob n p + prob n (fun x => ¬p x) = 1 := by
  unfold prob
  rw [← add_div,← Nat.cast_add,card_filter_add_card_filter_not,card_univ,
    div_self (by positivity)]

def logTwo (x : ℝ) := log x / log 2
def alphaZero (n : ℕ) := 2 * logTwo n - 2 * logTwo (logTwo n) + 2 * logTwo (exp 1 / 2) + 1
def cap (n : ℕ) := ⌊alphaZero n⌋₊
def expected (n j : ℕ) := (n.choose j : ℝ) / 2^(j.choose 2)
def theta (n : ℕ) := log (expected n (cap n)) / log n
def zig (t : ℝ) := max t (1-t) / 2
def width (n : ℕ) (s : ℝ) := (n : ℝ) ^ (zig (theta n) + s)
def median (n : ℕ) (m : ℝ) :=
  1/2 ≤ prob n (· ≤ m) ∧ 1/2 ≤ prob n (m ≤ ·)

def Upper : Prop :=
  ∃ m η : ℕ → ℝ, (∀ n, median n (m n)) ∧ Tendsto η atTop (𝓝 0) ∧
    Tendsto (fun n => prob n (fun x => |x - m n| ≤ width n (η n))) atTop (𝓝 1)

def Lower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ,
    Tendsto (fun n => prob n (fun x => x ∈ Set.Icc (a n) (a n + width n (-ε)))) atTop (𝓝 0)

def Conjecture10 : Prop := Upper ∧ Lower
end Response.Zigzag
