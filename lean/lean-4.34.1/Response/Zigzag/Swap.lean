module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
@[expose] public section
open Finset
open scoped Classical
namespace Response.Zigzag
variable {Ω : Type} [Fintype Ω]

theorem change_pair (f d : Ω × Ω → ℝ) (e : Equiv.Perm (Ω × Ω))
    (h : ∀ x, d (e x) = -d x) :
    2 * ∑ x, f x * d x = ∑ x, (f x - f (e x)) * d x := by
  have he := Equiv.sum_comp e (fun x => f x * d x)
  simp only [h,mul_neg,sum_neg_distrib] at he
  simp only [sub_mul,sum_sub_distrib]
  linarith

theorem bound_step (f d : Ω × Ω → ℝ) (e : Equiv.Perm (Ω × Ω))
    (h : ∀ x, d (e x) = -d x)
    (hf : ∀ x, |f x - f (e x)| ≤ 1) (hd : ∀ x, |d x| ≤ 1) :
    2 * ∑ x, f x * d x ≤ (Fintype.card Ω:ℝ)^2 := by
  rw [change_pair f d e h]
  have hx (x) : (f x - f (e x)) * d x ≤ 1 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hd x)).trans (hf x))
  exact (sum_le_sum (s := univ) fun x _ => hx x).trans_eq (by
    simp [Fintype.card_prod,sq])

theorem path_variance (f : Ω → ℝ) (n : ℕ) (a : ℕ → Ω × Ω → ℝ)
    (hb : ∀ x, a 0 x = f x.1) (he : ∀ x, a n x = f x.2)
    (h : ∀ j < n, ∃ e : Equiv.Perm (Ω × Ω), ∀ x,
      a j (e x) - a (j+1) (e x) = -(a j x - a (j+1) x) ∧
      |f x.1 - f (e x).1| ≤ 1 ∧ |a j x - a (j+1) x| ≤ 1) :
    ∑ x : Ω × Ω, (f x.1 - f x.2)^2 ≤ n * (Fintype.card Ω:ℝ)^2 := by
  have hs := Equiv.sum_comp (Equiv.prodComm Ω Ω)
    (fun x => f x.1 * (f x.1 - f x.2))
  simp only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap] at hs
  have hu (j) (hj : j ∈ range n) : 2 * ∑ x, f x.1 * (a j x - a (j+1) x) ≤ (Fintype.card Ω:ℝ)^2 := by
    obtain ⟨e,hj'⟩ := h j (mem_range.mp hj)
    exact bound_step (fun x => f x.1) (fun x => a j x - a (j+1) x) e
      (fun x => (hj' x).1) (fun x => (hj' x).2.1) (fun x => (hj' x).2.2)
  have ho := sum_le_sum hu
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm] at ho
  simp only [← mul_sum,sum_range_sub',hb,he] at ho
  have hsq (x : Ω × Ω) : (f x.1 - f x.2)^2 =
      f x.1 * (f x.1 - f x.2) + f x.2 * (f x.2 - f x.1) := by ring
  simp only [hsq,sum_add_distrib,hs]
  linarith

theorem centre_cost [Nonempty Ω] (f : Ω → ℝ) {b : ℝ}
    (h : ∑ x : Ω × Ω, (f x.1 - f x.2)^2 ≤ b * (Fintype.card Ω:ℝ)^2) :
    ∃ c : ℝ, ∑ i, (f i - c)^2 ≤ b * Fintype.card Ω := by
  by_contra! hn
  have ha := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => hn (f i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at ha
  rw [Fintype.sum_prod_type] at h
  linarith
end Response.Zigzag
