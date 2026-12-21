module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Response.Zigzag.Path
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Palm
variable {I Ω : Type} [Fintype Ω] {P : Palm I Ω}
  {i : I} {s : Finset I} {d : I → I → ℝ} {f : Finset I → ℝ}

theorem actual_step (P : Palm I Ω) (s : Finset I) (f : Finset I → ℝ) (i : I) :
    P.actual (insert i s) f =
      P.actual s f + P.p i * ∑ x, inc f i (s ∩ P.live (P.force i x)) := by
  have he (x) : f (insert i s ∩ P.live x) = f (s ∩ P.live x) +
      if i ∈ P.live x then inc f i (s ∩ P.live x) else 0 := by
    by_cases h : i ∈ P.live x
    · have hu : insert i s ∩ P.live x = insert i (s ∩ P.live x) := by ext; simp; grind
      rw [hu,ite_eq_left h,inc]; ring
    have hu : insert i s ∩ P.live x = s ∩ P.live x := by ext; simp; grind
    rw [hu,ite_eq_right h,add_zero]
  rw [← P.law i (fun x => inc f i (s ∩ P.live x))]
  simp only [actual,he,sum_add_distrib]

theorem Bound.replace (h : P.Bound (insert i s) d f) (hi : i ∉ s) :
    P.actual (insert i s) f ≤
      (1-P.p i) * P.actual s f + P.p i * P.actual s (fun A => f (insert i A)) +
      ∑ j ∈ s, P.cov i j * d i j := by
  have hx := sum_le_sum (s := univ) fun x _ => h.step hi x
  rw [sum_sub_distrib,sum_comm (s := univ) (t := s)] at hx
  simp only [← sum_mul] at hx
  have he := mul_le_mul_of_nonneg_left hx (P.range i).1
  rw [actual_step]
  have ha : ∑ x, inc f i (s ∩ P.live x) =
      P.actual s (fun A => f (insert i A)) - P.actual s f := by
    simp only [inc,actual,sum_sub_distrib]
  rw [ha] at he
  simp only [cov,mul_assoc,← mul_sum]
  linarith

variable (P) in
def iid (s : Finset I) (f : Finset I → ℝ) :=
  ∑ A ∈ s.powerset, ((∏ j ∈ A, P.p j) * ∏ j ∈ s \ A, (1-P.p j)) * f A

theorem iid_step (P : Palm I Ω) (hi : i ∉ s) (f : Finset I → ℝ) :
    P.iid (insert i s) f =
      (1-P.p i) * P.iid s f + P.p i * P.iid s (fun A => f (insert i A)) := by
  unfold iid
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro A hA
    have hn : i ∉ A := fun he => hi (mem_powerset.mp hA he)
    have hu : insert i s \ A = insert i (s \ A) := by ext; simp; grind
    rw [hu,prod_insert (by simp [hi])]
    ring
  apply sum_congr rfl
  intro A hA
  have hn : i ∉ A := fun he => hi (mem_powerset.mp hA he)
  have hu : insert i s \ insert i A = s \ A := by ext; simp; grind
  rw [hu,prod_insert hn]
  ring
end Response.Zigzag.Palm
