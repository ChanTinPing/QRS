module

public import CriticalQueryExposureOverlap
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

/-!
# Exact conversion of pair overcount to true triple-codegree witnesses
Two distinct old processed parents plus the current parent support the same
queried label only when those are genuinely three host-neighbor incidences.
The two old parents are ordered here; the factor two is explicit.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

set_option linter.unusedSectionVars false in
theorem offDiag_card_eq_twice_choose (S : Finset V) :
    S.offDiag.card = 2 * S.card.choose 2 := by
  apply Nat.cast_inj (R := ℝ).mp
  rw [offDiag_card,Nat.cast_mul,Nat.cast_choose_two]
  have h : S.card ≤ S.card * S.card := by
    cases hS : S.card with
    | zero => simp
    | succ n =>
      exact Nat.le_mul_of_pos_left (n+1) (Nat.zero_lt_succ n)
  rw [Nat.cast_sub h,Nat.cast_mul]
  ring

/-- Sum over ordered distinct old parents of their shared host-neighbors
in C equals twice the sum of choose(multiplicity,2) over sites in C. -/
theorem ordered_triple_witness_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Finset V) :
    (∑ e ∈ D.offDiag, (hostHits G e.1 C ∩ hostHits G e.2 C).card) =
      2 * ∑ z ∈ C, (hostHits G z D).card.choose 2 := by
  classical
  have hc (e : V × V) : hostHits G e.1 C ∩ hostHits G e.2 C =
      C.filter (fun z => G.Adj z e.1 ∧ G.Adj z e.2) := by
    ext z
    simp only [hostHits,mem_inter,mem_filter]
    exact ⟨fun ⟨⟨hu,h1⟩,_,h2⟩ => ⟨hu,h1.symm,h2.symm⟩,
      fun ⟨hu,h1,h2⟩ => ⟨⟨hu,h1.symm⟩,hu,h2.symm⟩⟩
  have he (z : V) : D.offDiag.filter (fun e => G.Adj z e.1 ∧ G.Adj z e.2) =
      (hostHits G z D).offDiag := by
    ext e
    simp only [hostHits,mem_filter,mem_offDiag]
    tauto
  simp only [hc,card_filter]
  rw [sum_comm]
  have hk (z : V) :
      (∑ e ∈ D.offDiag, if G.Adj z e.1 ∧ G.Adj z e.2 then 1 else 0) =
        2 * (hostHits G z D).card.choose 2 := by
    rw [← card_filter,he,offDiag_card_eq_twice_choose]
  simp only [hk,← mul_sum]

theorem actual_pair_overcount_le_ordered_triples (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D C : Finset V) (hCP : C ⊆ P) :
    2 * ((∑ z ∈ C, (hostHits G z D).card)-(C ∩ neighborUnion G P D).card) ≤
      ∑ e ∈ D.offDiag, (hostHits G e.1 C ∩ hostHits G e.2 C).card := by
  rw [ordered_triple_witness_count]
  exact Nat.mul_le_mul_left 2 (pair_overcount_le_triples G P D C hCP).2

#print axioms ordered_triple_witness_count
#print axioms actual_pair_overcount_le_ordered_triples
end
end JSP960.CriticalQuery.FixedSample

