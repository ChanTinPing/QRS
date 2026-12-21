module

public import Response.Regular.ChannelLift
public import Response.Regular.ChannelSoftStep
public import Response.Regular.SlotEstimates
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem constant_step (g : FixedInput C (n+1) p) (v : Labels C → ℝ)
    (hv : ∀ i j, allowed i j → v (i,j) = v (none,none)) :
    (Slot.reduced C (n+1) p *ᵥ v) (none,none) = 0 := by
  have act (i j) (ok : allowed i j) : v (i,j) = v (none,j) :=
    (hv i j ok).trans (hv none j trivial).symm
  have z (i : C) : base v i = 0 := sub_eq_zero.mpr (hv none (some i) trivial)
  have cut (a : Labels C) : headTable p (n+1) a.1 a.2 * v a =
      headTable p (n+1) a.1 a.2 * v (none,none) := by
    obtain ⟨i,j⟩ := a
    by_cases ok : allowed i j
    · rw [hv i j ok]
    simp [head_formula g.equation g.norm,ok]
  have norm : (∑ a : Labels C, headTable p (n+1) a.1 a.2) = 1 := by
    rw [Fintype.sum_prod_type]
    have b := Pivot.single_base g
    exact table_unit b.law (by positivity) b.norm
  rw [subtract g _ (none,none) trivial,row_action g v act (none,none) trivial]
  simp only [z,zero_mul,sum_const_zero,add_zero,cut,← sum_mul,norm,one_mul,sub_self]

theorem laws (g : FixedInput C (n+1) p) :
    Laws (Slot.reduced C (n+1) p) (rare p (Fintype.card C) n)
      (beta p (Fintype.card C) n) (beta p (Fintype.card C) n - gamma p (Fintype.card C) n) := by
  refine ⟨dead g,?_,?_,root_action g,constant_step g⟩
  · intro v i j ne
    rw [hard,subtract g _ (some i,some j) (by simpa [allowed] using Ne.symm ne),subtract g _ (none,some j) trivial,
      sub_sub_sub_cancel_right]
    exact hard_step g v i j ne
  intro v hv i
  rw [soft,subtract g _ (some i,none) (by simp [allowed]),subtract g _ (none,none) trivial,sub_sub_sub_cancel_right]
  exact soft_step g v hv i

end Response.Regular.Channel
