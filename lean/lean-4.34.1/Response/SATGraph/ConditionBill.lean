module

public import Response.SATGraph.Selection
@[expose] public section

/-!
# Exact unnormalised restriction and a two-sided deletion fee
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {X : Type} [Fintype X] [Nonempty X] (H : X → Prop)
    [Nonempty {x // H x}] (f : X → ℝ)

theorem uniform_keep :
    avg (uniform X) (fun x => if H x then f x else 0) =
      avg (uniform X) (fun x => if H x then (1:ℝ) else 0) *
      avg (uniform {x // H x}) (fun x => f x.val) := by
  let q := uniform X
  have h : ∀ g : X → ℝ, avg q (fun x => if H x then g x else 0) =
      (Fintype.card X:ℝ)⁻¹ * ∑ x : {x // H x}, g x.val := by
    intro g
    simpa only [q,keep,ite_mul,one_mul,zero_mul,uniform,← mul_sum] using mass_keep q H g
  rw [h f,h (fun _ => 1)]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  conv_rhs => rhs; simp only [avg,uniform,← mul_sum]
  have hx : (Fintype.card {x // H x}:ℝ) ≠ 0 := by positivity
  rw [mul_assoc,← mul_assoc (Fintype.card {x // H x}:ℝ),mul_inv_cancel₀ hx,one_mul]

omit [Nonempty X] in
theorem abs_avg_bound (q : Probe.Law X) {F : X → ℝ} {C : ℝ} (hf : ∀ x, |F x| ≤ C) :
    |avg q F| ≤ C := by
  exact (abs_avg q F).trans
    ((Probe.mono q (g:=fun _ => C) hf).trans_eq (avg_const _ _))

theorem uniform_drop (hf : ∀ x, |f x| ≤ 1) :
    |avg (uniform X) f - avg (uniform {x // H x}) (fun x => f x.val)| ≤
      2 * avg (uniform X) (fun x => if H x then (0:ℝ) else 1) := by
  let z := avg (uniform {x // H x}) (fun x => f x.val)
  have hz : |z| ≤ 1 := abs_avg_bound _ (fun x => hf x.val)
  have d₁ (x) : f x = (if H x then f x else 0) + (if H x then 0 else f x) := by
    split <;> simp
  have d₂ (x) : (if H x then (1:ℝ) else 0) = 1 - (if H x then 0 else 1) := by
    split <;> simp
  conv_lhs => arg 1; lhs; rw [funext d₁,Probe.add,uniform_keep,funext d₂,avg_sub,avg_const]
  let a := avg (uniform X) (fun x => if H x then (0:ℝ) else 1)
  have ha : 0 ≤ a := Probe.nonneg _ fun x => by split <;> norm_num
  let b := avg (uniform X) (fun x => if H x then 0 else f x)
  have hb : |b| ≤ a := (abs_avg _ _).trans (Probe.mono _ fun x => by
    split; simp; exact hf x)
  change |(1-a)*z + b - z| ≤ 2*a
  rw [show (1-a)*z + b - z = b-a*z by ring]
  exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_nonneg ha]; nlinarith)

end Response.SATGraph
