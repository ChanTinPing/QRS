module

public import Response.ER.Transversal
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Probe

def uniform (Y : Type) [Fintype Y] [Nonempty Y] : Law Y where
  w _ := (Fintype.card Y:ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable (j : J → Y)

def count (s : Finset J) (j l : J → Y) := (s.filter (fun u => j u = l u)).card
def moment (s : Finset J) (P : ℕ → ℝ) :=
  avg (iid (uniform Y) J) (fun l => (count s j l:ℝ) * P (count s j l))

theorem peel (s : Finset J) (P : ℕ → ℝ) :
    moment j s P = ∑ u ∈ s, (Fintype.card Y:ℝ)⁻¹ *
      avg (iid (uniform Y) J) (fun l => P (count (s.erase u) j l + 1)) := by
  have h (l : J → Y) : (count s j l:ℝ) * P (count s j l) =
      ∑ u ∈ s, if j u = l u then P (count s j l) else 0 := by
    rw [← sum_filter]
    simp [count]
  simp only [moment,h,avg_sum]
  apply sum_congr rfl
  intro u hu
  rw [refresh _ u]
  have hh (x : Y) (l : J → Y) : count s j (Function.update l u x) =
      count (s.erase u) j l + (if j u = x then 1 else 0) := by
    have he : ((s.erase u).filter (fun v => j v = Function.update l u x v)) =
        (s.erase u).filter (fun v => j v = l v) := by
      apply filter_congr
      intro v hv
      rw [Function.update_of_ne (mem_erase.mp hv).1]
    unfold count
    conv_lhs => rw [← insert_erase hu,filter_insert,he,Function.update_self]
    split
    · rw [card_insert_of_notMem (by simp)]
    · simp
  simp only [hh,Function.update_self]
  unfold avg
  simp only [mul_ite,mul_zero,← ite_sum_zero,sum_ite_eq,mem_univ,ite_true,uniform]

theorem bound {P Q : ℕ → ℝ} {a M : ℝ}
    (h : ∀ n : ℕ, P (n+1) ≤ a + n * Q n) (hn : 0 ≤ a + M)
    (hq : ∀ s, moment j s Q ≤ M) (s : Finset J) :
    moment j s P ≤ (Fintype.card J:ℝ) * (Fintype.card Y:ℝ)⁻¹ * (a+M) := by
  rw [peel]
  apply le_trans (b := ∑ _u ∈ s, (Fintype.card Y:ℝ)⁻¹ * (a+M))
  · apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (mono _ (fun _ => h _))
    rw [add,avg_const]
    exact add_le_add le_rfl (hq _)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast s.card_le_univ) (by positivity)) hn

theorem first (s : Finset J) :
    moment j s (fun _ => 1) ≤ (Fintype.card J:ℝ) * (Fintype.card Y:ℝ)⁻¹ := by
  simpa using bound j (P := fun _ => 1) (Q := fun _ => 0) (a := 1) (M := 0)
    (by simp) (by norm_num) (by simp [moment]) s

def rate (J Y : Type) [Fintype J] [Fintype Y] := (Fintype.card J:ℝ) * (Fintype.card Y:ℝ)⁻¹

theorem two {p : ℝ} (hp : 0 ≤ p) (s : Finset J) :
    moment j s (fun n => if n = 1 then p else 1) ≤ rate J Y * (p + rate J Y) := by
  apply bound j (a := p) (Q := fun _ => 1) _ (by positivity) (first j)
  intro n
  cases n <;> simp; linarith [Nat.cast_nonneg (α := ℝ) ‹ℕ›]

theorem three {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : Finset J) :
    moment j s (fun n => if n = 1 then p else if n = 2 then q else 1) ≤
      rate J Y * (p + rate J Y * (q + rate J Y)) := by
  apply bound j (a := p) (Q := fun n => if n = 1 then q else 1) _
    (by unfold rate; positivity) (two j hq)
  intro n
  rcases n with _ | _ | n
  · simp
  · simp [hp]
  · simp; linarith [Nat.cast_nonneg (α := ℝ) n]
end Response.ER.Probe
