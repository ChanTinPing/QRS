module

public import Response.ER.Coins
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
open Finset
noncomputable section
namespace Response.Zigzag
variable {I : Type} [DecidableEq I] {S E : Finset I}

theorem sum_erase (p : Finset I → ℝ) (he : E ⊆ S) :
    ∑ G ∈ S.powerset, p (G \ E) =
    (2:ℝ)^E.card * ∑ G ∈ (S \ E).powerset, p G := by
  induction E using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i E hi ih =>
    have ht : i ∈ S := he (mem_insert_self _ _)
    have h1 : E ⊆ S.erase i := subset_erase.mpr ⟨(subset_insert _ _).trans he,hi⟩
    have h2 : S \ insert i E = (S.erase i) \ E := by ext; simp; tauto
    rw [h2,card_insert_of_notMem hi,pow_succ',mul_assoc,← ih h1]
    conv_lhs => rw [← insert_erase ht]
    rw [sum_powerset_insert (notMem_erase i S),two_mul]
    congr 1
    · apply sum_congr rfl
      intro G hG
      have hx : i ∉ G := fun h => notMem_erase i S (mem_powerset.mp hG h)
      congr 1
      ext j
      by_cases hn : j = i
      · simp [hn,hx]
      simp [hn]
    apply sum_congr rfl
    intro G hG
    have hx : i ∉ G := fun h => notMem_erase i S (mem_powerset.mp hG h)
    congr 1
    ext j
    by_cases hn : j = i
    · simp [hn,hx]
    simp [hn]

theorem density (p : Finset I → ℝ) (he : E ⊆ S) :
    ∑ G ∈ S.powerset, p (G \ E) =
    2^E.card * ∑ G ∈ S.powerset, if Disjoint G E then p G else 0 := by
  rw [sum_erase p he,← sum_filter]
  congr 2
  ext G
  simp only [mem_powerset,mem_filter]
  simp [subset_iff,Finset.disjoint_left]
  grind
end Response.Zigzag
