module

public import Response.Regular.Proposal
@[expose] public section

open Finset Real
noncomputable section
namespace Response.Regular
variable {V C : Type} [Fintype V] [DecidableEq C] [DecidableEq V] [Fintype C] {d : ℕ}

def coveredProposals (a b : V → C) (d : ℕ) :=
  (options a b d).powerset.filter fun s => ∀ v, 2 ≤ endpointCount markL markR s v

omit [Fintype C] in
theorem proposal_sum (a b : V → C) {w M : ℝ} (hw : 0 < w)
    (small : ∀ i, 2 * w * d^2 * colourSize a i ≤ M) :
    (∑ s ∈ coveredProposals a b d, w^s.card) ≤
      ∏ v, exp (1 + M) * (2 * w * d^2 * colourSize a (b v)) := by
  let x := fun v => 2 * w * d^2 * colourSize a (b v)
  have cap (v : V) (_ : v ∈ univ) : w * endpointCount markL markR (options a b d) v / 2 ≤ x v := by
    have n := Nat.cast_le (α:=ℝ) |>.mpr (proposal_deg a b v d)
    push_cast at n
    unfold x
    linarith only [mul_le_mul_of_nonneg_left n hw.le]
  refine (two_marks markL markR (fun e _ => mem_univ _) (fun e _ => mem_univ _)
    hw cap (A := coveredProposals a b d)
    (fun _ h => mem_powerset.mp (mem_filter.mp h).1)
    (fun _ h v _ => (mem_filter.mp h).2 v)).trans ?_
  unfold x
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun v _ =>
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add le_rfl (small (b v)))) (by positivity))

theorem witness_sum (a : V → C) {w M : ℝ} (hw : 0 < w)
    (small : ∀ i, 2 * w * d^2 * colourSize a i ≤ M) :
    (∑ b : V → C, ∑ s ∈ coveredProposals a b d, w^s.card) ≤
      (exp (1 + M) * (2 * w * d^2 * Fintype.card V)) ^ Fintype.card V := by
  refine (sum_le_sum (s:=univ) (fun b _ => proposal_sum a b hw small)).trans_eq ?_
  have sz : ∑ c, (colourSize a c:ℝ) = Fintype.card V := by
    simpa [colourSize] using sum_fiberwise (univ : Finset V) a (fun _ => (1:ℝ))
  rw [← Fintype.prod_sum (κ:=fun _ : V => C) (fun _ c =>
    exp (1 + M) * (2 * w * d^2 * colourSize a c))]
  simp only [← mul_sum, sz, prod_const, card_univ]

end Response.Regular
