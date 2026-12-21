module

public import Response.ER.Fibre
public import Mathlib.Data.Fintype.Perm
@[expose] public section

open Finset Equiv Response.ER Response.ER.Warning Response.ER.Balance
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V Ω C S T L : Type}

theorem projection_mean [Fintype Ω] [Nonempty Ω] [Fintype C] [Nonempty C]
    (z : Ω → C) (f : C → ℝ) (y : Ω → Perm C)
    (sample : ∀ a, ∃ e : Perm Ω, ∀ w, z (e w) = y w a) :
    mean (fun w => f (z w)) = mean f := by
  have eq (a : C) : ∑ w, f (z w) = ∑ w, f (y w a) := by
    obtain ⟨e,h⟩ := sample a
    rw [← Equiv.sum_comp e (fun w => f (z w))]
    simp only [h]
  have h : (Fintype.card C:ℝ) * (∑ w, f (z w)) = Fintype.card Ω * (∑ a, f a) := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    rw [sum_congr rfl (fun a _ => eq a),sum_comm]
    simp only [Equiv.sum_comp (y _) f,sum_const,nsmul_eq_mul,card_univ]
  unfold mean
  exact (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
    (by rw [mul_comm,mul_comm _ (Fintype.card Ω:ℝ)]; exact h)

def flipAt {A : V → Type} (i : V) (x : (v : V) → A v) (y : (v : V) → A v) :=
  fun v => if v = i then y v else x v

def blockSwap {A : V → Type} (i : V) : Perm (((v : V) → A v) × ((v : V) → A v)) :=
  Function.Involutive.toPerm (f:=fun z => (flipAt i z.1 z.2,flipAt i z.2 z.1)) (by
    rintro ⟨x,y⟩
    exact Prod.ext (funext fun v => by by_cases h : v = i <;> simp [flipAt,h])
      (funext fun v => by by_cases h : v = i <;> simp [flipAt,h]))

theorem independent_half [Fintype V] [DecidableEq V] [Fintype T]
    {A : V → Type} [∀ v, Fintype (A v)] [∀ v, Nonempty (A v)]
    (g : V → L) (j : V → V) (same : ∀ v w, j v = j w → g w = g v)
    (f : T → V → ((i : V) → A i) → ℝ)
    (hf : ∀ t v z, f t v z ∈ Set.Icc (0:ℝ) 1)
    (localAt : ∀ t v (z z' : (i : V) → A i), z (j v) = z' (j v) → f t v z = f t v z')
    {δ : ℝ} (hd : 0 < δ)
    (cost : 2 * Fintype.card T * ∑ v, ((Net.block g v).card:ℝ) ≤ δ^2) :
    Fintype.card ((i : V) → A i) ≤ 2 * (balanced f δ).card := by
  refine simultaneous f hf (Net.block g) ?_ hd cost
  intro t v w out
  have ne : j w ≠ j v := fun e => out (mem_filter.mpr ⟨mem_univ _,same v w e.symm⟩)
  refine ⟨blockSwap (j v),fun _ => localAt _ _ _ _ ?_,fun _ => localAt _ _ _ _ ?_⟩
  · simp [blockSwap,Function.Involutive.toPerm,flipAt]
  · simp [blockSwap,Function.Involutive.toPerm,flipAt,ne]

end Response.Regular.Twin
