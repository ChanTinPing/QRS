module

public import Response.ER.Law
public import Mathlib.Analysis.SpecialFunctions.Exp
@[expose] public section
open Real Finset Set
noncomputable section
namespace Response.ER.Probe

variable {X C : Type}
abbrev Family (X C : Type) := Set (X → Option C)

def hit (x y : X) (F : Family X C) : Family X C :=
  {σ | σ ∈ F ∧ ∀ i, σ x ≠ some i ∨ σ y ≠ some i}

def avoid (i : C) (x : X) (F : Family X C) : Family X C :=
  {σ | σ ∈ F ∧ σ x ≠ some i}

variable [Fintype X]

structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def avg (μ : Law X) (f : X → ℝ) := ∑ x, μ.w x * f x
variable (μ : Law X)

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

@[simp] theorem avg_const (c : ℝ) : avg μ (fun _ => c) = c := by
  rw [avg,← sum_mul,μ.total,one_mul]

theorem add (f g : X → ℝ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by simp only [avg,mul_add,sum_add_distrib]

theorem scale (a : ℝ) (f : X → ℝ) : avg μ (fun x => a * f x) = a * avg μ f := by
  simp only [avg,mul_sum,mul_left_comm]

theorem swap {Y : Type} [Fintype Y] (ν : Law Y) (f : X → Y → ℝ) :
    avg μ (fun x => avg ν (f x)) = avg ν (fun y => avg μ (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg μ f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)

open scoped Classical in
def survives : ℕ → Family X C → ℝ
  | 0, F => if F.Nonempty then 1 else 0
  | n+1, F => avg μ (fun x => avg μ (fun y => survives n (hit x y F)))

theorem mem (n : ℕ) (F : Family X C) : survives μ n F ∈ Icc (0:ℝ) 1 := by
  induction n generalizing F with
  | zero => rw [survives]; split <;> simp
  | succ n ih =>
    rw [survives]
    exact ⟨nonneg μ fun x => nonneg μ fun y => (ih _).1,
      (mono μ (g := fun _ => 1) fun x => (mono μ (g := fun _ => 1)
        fun y => (ih _).2).trans_eq (avg_const μ _)).trans_eq (avg_const μ _)⟩

theorem subadd (n : ℕ) {F G H : Family X C} (h : F ⊆ G ∪ H) :
    survives μ n F ≤ survives μ n G + survives μ n H := by
  induction n generalizing F G H with
  | zero =>
    classical
    simp only [survives]
    split
    · rename_i hs
      obtain ⟨σ,hσ⟩ := hs
      rcases h hσ with hg|hh
      · simp only [show G.Nonempty from ⟨σ,hg⟩,ite_true]
        split <;> norm_num
      · simp only [show H.Nonempty from ⟨σ,hh⟩,ite_true]
        split <;> norm_num
    split_ifs <;> norm_num
  | succ n ih =>
    simp only [survives,← add]
    exact mono μ fun x => mono μ fun y => ih (by
      rintro σ ⟨hf,hs⟩
      rcases h hf with ha|ha
      · exact Or.inl ⟨ha,hs⟩
      · exact Or.inr ⟨ha,hs⟩)

theorem decreasing (n : ℕ) (F : Family X C) :
    survives μ (n+1) F ≤ survives μ n F := by
  induction n generalizing F with
  | zero =>
    have h (x y : X) : survives μ 0 (hit x y F) ≤ survives μ 0 F := by
      simp only [survives]
      split
      · rename_i hs
        obtain ⟨σ,hσ⟩ := hs
        simp only [show F.Nonempty from ⟨σ,hσ.1⟩,ite_true,le_refl]
      · exact (mem μ 0 F).1
    rw [survives]
    exact (mono μ (g := fun _ => survives μ 0 F)
      fun x => (mono μ (g := fun _ => survives μ 0 F) (h x)).trans_eq (avg_const μ _)).trans_eq (avg_const μ _)
  | succ n ih =>
    simp only [survives] at ih ⊢
    exact mono μ fun x => mono μ fun y => ih _

end Response.ER.Probe
