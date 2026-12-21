module

public import Response.ER.Transversal
public import Response.Regular.Pairings
@[expose] public section
open Finset Real Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

omit [Fintype A] [DecidableEq I] in
theorem hist_sum (w : I → A) (a : A) :
    histogram w a = ∑ i, if w i = a then (1:ℕ) else 0 := by
  rw [histogram,Fintype.card_subtype,← sum_filter]
  simp

omit [DecidableEq I] in
theorem total (w : I → A) : ∑ a, histogram w a = Fintype.card I := by
  simp only [hist_sum]
  rw [sum_comm]
  simp

omit [Fintype A] in
theorem update (w : I → A) (i : I) (x a : A) :
    histogram (Function.update w i x) a + (if w i = a then 1 else 0) =
      histogram w a + (if x = a then 1 else 0) := by
  simp only [hist_sum]
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ
    (fun j => if w j = a then (1:ℕ) else 0) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, (if Function.update w i x j = a then (1:ℕ) else 0) =
      ∑ j ∈ univ.erase i, (if w j = a then (1:ℕ) else 0) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [Function.update_self,he]
  omega

def mass (I : Type) [Fintype I] [DecidableEq I] (p : Probe.Law A) (h : A → ℕ) :=
  avg (iid p I) (fun w => if histogram w = h then 1 else 0)

variable (p : Probe.Law A)

theorem pointed (h : A → ℕ) (x : A) :
    mass I p h * h x = p.w x * ∑ i : I, avg (iid p I)
      (fun w => if histogram (Function.update w i x) = h then 1 else 0) := by
  have he (w : I → A) :
      (if histogram w = h then (1:ℝ) else 0) * h x =
      ∑ i, if w i = x then (if histogram w = h then (1:ℝ) else 0) else 0 := by
    by_cases hw : histogram w = h
    · rw [← hw,hist_sum]; simp
    simp [hw]
  rw [mass,← scale_right]
  simp only [he,avg_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [refresh p i]
  simp only [Function.update_self,avg,← ite_sum_zero,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true,mul_sum]

theorem tilt {h g : A → ℕ} {x y : A}
    (ht : ∀ a, g a + (if x = a then 1 else 0) = h a + (if y = a then 1 else 0)) :
    mass I p h * h x * p.w y = mass I p g * g y * p.w x := by
  have he (i : I) (w : I → A) : histogram (Function.update w i x) = h ↔
      histogram (Function.update w i y) = g := by
    constructor <;> intro he <;> ext a <;>
      have hx := update w i x a <;> have hy := update w i y a <;>
      specialize ht a <;> have hh := congrFun he a <;> omega
  rw [pointed,pointed]
  simp only [he]
  ring
end Response.ER.Profile
