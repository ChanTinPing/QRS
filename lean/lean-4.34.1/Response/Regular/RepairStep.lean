module

public import Response.Regular.RepairInject
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def good (src : W → V) (R : W → W → Prop) (U : Finset W) (t : Finset Ω)
    (r : Ω → W → W) (d K : ℕ) (μ B : ℝ) :=
  t.filter fun ω =>
    (cyclic src R U (r ω)).card ≤ K ∧ mass src R U (r ω) ≤ B*Fintype.card V ∧
    μ*Fintype.card V + 4*(d:ℝ)*K ≤ (reserve src R U (r ω)).card

def forests (src : W → V) (R : W → W → Prop) (U : Finset W)
    (t : Finset Ω) (r : Ω → W → W) :=
  t.filter fun ω => cyclic src R U (r ω) = ∅

include D in
theorem next_move (app : Applicable src R) {d K : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d)
    {μ B : ℝ} {ω : Ω} (h : ω ∈ good src R U t r d (K+1) μ B)
    {i j : W} (m : Move src R U (r ω) i j) :
    D.sw (r ω i) j ω ∈ good src R U t r d K μ (B+4) := by
  obtain ⟨hw,k,z,s⟩ := mem_filter.mp h
  have a := m.stays _ m.im
  refine mem_filter.mpr ⟨D.into _ a _ m.jm ω hw,?_⟩
  have e : r (D.sw (r ω i) j ω) = switched (r ω) i j := D.action _ a _ m.jm ω hw
  rw [e]
  refine ⟨Nat.le_of_lt_succ ((m.decreases app.2).trans_le k),?_,?_⟩
  · rw [add_mul]
    exact (m.mass_step).trans (add_le_add z le_rfl)
  · have u := Nat.cast_le (α:=ℝ) |>.mpr (m.reserve_step deg)
    push_cast at u s
    linarith only [s,u]

include D in
theorem step (app : Applicable src R) {d K : ℕ} (deg : ∀ v, (sockets src U v).card ≤ d)
    {μ B : ℝ} (pos : 0 < μ) (N : 0 < Fintype.card V) :
    ((good src R U t r d (K+1) μ B).card:ℝ) ≤
      (forests src R U t r).card + ((d:ℝ)^2*(B+4)/μ) * (good src R U t r d K μ (B+4)).card := by
  let X := good src R U t r d (K+1) μ B
  let F := forests src R U t r
  let Y := good src R U t r d K μ (B+4)
  have h := inject D src R app (s:=X \ F) (h:=Y)
    (fun ω hw => (mem_filter.mp (mem_sdiff.mp hw).1).1)
    (fun ω hw => ne_empty_iff_nonempty.mp fun e => (mem_sdiff.mp hw).2
      (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1,e⟩))
    (fun ω hw _ _ m => next_move D src R app deg (mem_sdiff.mp hw).1 m)
  have lower (ω) (hw : ω ∈ X \ F) :
      μ * Fintype.card V ≤ ((reserve src R U (r ω)).card:ℝ) :=
    (le_add_of_nonneg_right (by positivity)).trans (mem_filter.mp (mem_sdiff.mp hw).1).2.2.2
  have upper (ω) (hw : ω ∈ Y) :
      ((choices src R U (r ω)).card:ℝ) ≤ (d:ℝ)^2 * ((B+4)*Fintype.card V) :=
    (choice_bound src R U (r ω) deg).trans (mul_le_mul_of_nonneg_left
      (mem_filter.mp hw).2.2.1 (by positivity))
  have g := (sum_le_sum lower).trans ((by
    simp only [← Nat.cast_sum]
    exact Nat.cast_le.mpr h : (∑ ω ∈ X \ F, ((reserve src R U (r ω)).card:ℝ)) ≤
      ∑ ω ∈ Y, ((choices src R U (r ω)).card:ℝ)).trans (sum_le_sum upper))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at g
  have c : (X.card:ℝ) ≤ F.card + ((X \ F).card:ℝ) := by
    exact_mod_cast (show X.card ≤ F.card + (X \ F).card by rw [add_comm]; exact card_le_card_sdiff_add_card)
  refine c.trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card V:ℝ))
  linarith only [g]

end Response.Regular.Repair
