module

public import ZigzagRepairNextTrial
@[expose] public section

/-! At the transition, work on the observed fibre itself. No new
colours are charged and the retained statistic may use the full graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {G H : Graph n} {K : ℕ} {ε : ℝ}

def OnFibre (G H : Graph n) (b K : ℕ) : Prop :=
  ∃ (T : Finset (Label n b)) (U : Finset (Label n (b+1))) (P : Finset (Block n)) (k : ℕ),
    T ⊆ seen G b ∧ U ⊆ seen G (b+1) ∧ P ∈ parts (left T U) b k ∧
    k + T.card + U.card ≤ K ∧ Disjoint H.val (internal P)

theorem OnFibre.colour (hb : 2 ≤ b) (hH : H ∈ fibre (seen G b)) (h : OnFibre G H b K) :
    chi H ≤ K := by
  obtain ⟨T,U,P,k,ht,hu,hp,budget,dis⟩ := h
  have same := (mem_filter.mp hH).2
  have same' := larger hb same (Nat.le_succ b)
  have bound := chi_le_append H ∅ T U (same.symm ▸ ht) (same'.symm ▸ hu) P hp
    (dis.mono_left sdiff_subset)
  rw [card_empty,add_zero] at bound
  exact bound.trans budget

def ConditionalBudget (G : Graph n) (b K : ℕ) (ε : ℝ) : Prop :=
  ∃ z : Graph n → ℝ,
    (∀ H ∈ fibre (seen G b), z H ≠ 0 → OnFibre G H b K) ∧
    (∑ H ∈ fibre (seen G b), (1-z H)^2) ≤ (fibre (seen G b)).card * ε

theorem ConditionalBudget.bound (hb : 2 ≤ b) (h : ConditionalBudget G b K ε) :
    (((fibre (seen G b)).filter (fun H => K < chi H)).card:ℝ) ≤
      (fibre (seen G b)).card * ε := by
  obtain ⟨z,support,acc⟩ := h
  refine le_trans ?_ acc
  let S := (fibre (seen G b)).filter (fun H => K < chi H)
  have scale : (S.card:ℝ) = ∑ H ∈ S, (1-z H)^2 := by
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by simp
      _ = _ := by
        refine sum_congr rfl fun H hh => ?_
        obtain ⟨hf,bad⟩ := mem_filter.mp hh
        have zero : z H = 0 := by
          by_contra hz
          exact bad.not_ge ((support H hf hz).colour hb hf)
        simp [zero]
  exact scale.le.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))

#print axioms ConditionalBudget.bound

end Response.Zigzag.Replica.FibreRepair
