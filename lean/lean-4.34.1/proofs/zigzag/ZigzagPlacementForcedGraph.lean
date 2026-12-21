module

public import ZigzagDenseTagDeficit
public import ZigzagForcedTop
@[expose] public section

/-! Edge count and degree bounds for the true union of forcing pairs
from two placements. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b : ℕ}

theorem internal_legal (P : Finset (Block n)) : internal P ⊆ ER.pairs n := by
  intro e he
  obtain ⟨D,_,h⟩ := mem_biUnion.mp he
  exact inside_subset D h

theorem internal_card_bound {P : Finset (Block n)} (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (cap : ∀ S ∈ P, S.card ≤ b) :
    ((internal P).card:ℝ) ≤ (n:ℝ)*b := by
  have h : ∑ S ∈ P, S.card ≤ n := by
    calc
      _ = (P.biUnion id).card := (card_biUnion dis).symm
      _ ≤ _ := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have under : ((internal P).card:ℝ) ≤ ∑ S ∈ P, ((inside S).card:ℝ) := by
    unfold internal
    exact_mod_cast card_biUnion_le
  refine under.trans ((sum_le_sum (g:=fun S => (S.card:ℝ)*b) fun S hs => ?_).trans ?_)
  · rw [inside_size,Nat.cast_choose_two]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card)
      (sub_nonneg.mpr (Nat.cast_le.mpr (cap S hs) : (S.card:ℝ) ≤ b)),Nat.cast_nonneg (α:=ℝ) S.card,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (Nat.cast_nonneg (α:=ℝ) b)]
  · rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast h

private theorem classDegree_le (S : Block n) (v : Fin n) :
    forcedDegree (inside S) v ≤ S.card := by
  unfold forcedDegree
  let f (e : Fin n × Fin n) := if e.1 = v then e.2 else e.1
  apply card_le_card_of_injOn f
  · intro e he
    have h := mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1
    unfold f
    split <;> simp_all
  · rintro ⟨a,b⟩ hh ⟨a',b'⟩ hh' eq
    obtain ⟨he,hh⟩ := mem_filter.mp hh
    obtain ⟨he',hh'⟩ := mem_filter.mp hh'
    have ab := (mem_filter.mp he).2
    have ab' := (mem_filter.mp he').2
    simp only [Hazard.ends,mem_insert,mem_singleton] at hh hh'
    change a < b at ab
    change a' < b' at ab'
    change ((if a = v then b else a) = (if a' = v then b' else a')) at eq
    rcases hh with h|h <;> rcases hh' with h'|h'
    · rw [ite_eq_left h.symm,ite_eq_left h'.symm] at eq
      exact Prod.ext (h.symm.trans h') eq
    · have hne : a' ≠ v := by omega
      rw [ite_eq_left h.symm,ite_eq_right hne] at eq
      omega
    · have hne : a ≠ v := by omega
      rw [ite_eq_right hne,ite_eq_left h'.symm] at eq
      omega
    · have hne : a ≠ v := by omega
      have hne' : a' ≠ v := by omega
      rw [ite_eq_right hne,ite_eq_right hne'] at eq
      exact Prod.ext eq (h.symm.trans h')

theorem internal_degree_bound {P : Finset (Block n)} (dis : (P : Set (Block n)).PairwiseDisjoint id)
    (cap : ∀ S ∈ P, S.card ≤ b) (v : Fin n) :
    forcedDegree (internal P) v ≤ b := by
  by_cases h : ∃ S ∈ P, v ∈ S
  · obtain ⟨S,hS,hv⟩ := h
    have sub : (internal P).filter (fun e => v ∈ Hazard.ends e) ⊆
        (inside S).filter (fun e => v ∈ Hazard.ends e) := by
      intro e he
      obtain ⟨hp,hv'⟩ := mem_filter.mp he
      obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hp
      have eT : v ∈ T := Hazard.end_sub ht hv'
      have eq : S = T := by
        by_contra ne
        exact disjoint_left.mp (dis hS hT ne) hv eT
      exact mem_filter.mpr ⟨eq.symm ▸ ht,hv'⟩
    exact (card_le_card sub).trans ((classDegree_le S v).trans (cap S hS))
  · have empty : (internal P).filter (fun e => v ∈ Hazard.ends e) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      obtain ⟨hp,hv'⟩ := mem_filter.mp he
      obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hp
      exact h ⟨T,hT,Hazard.end_sub ht hv'⟩
    simp [forcedDegree,empty]

theorem twoPlacements_forcing_bounds {P Q : Finset (Block n)}
    (pdis : (P : Set (Block n)).PairwiseDisjoint id) (qdis : (Q : Set (Block n)).PairwiseDisjoint id)
    (pcap : ∀ S ∈ P, S.card ≤ b) (qcap : ∀ S ∈ Q, S.card ≤ b) :
    internal P ∪ internal Q ⊆ ER.pairs n ∧
      (((internal P ∪ internal Q).card:ℕ):ℝ) ≤ 2*(n:ℝ)*b ∧
      ∀ v, forcedDegree (internal P ∪ internal Q) v ≤ 2*b := by
  refine ⟨union_subset (internal_legal P) (internal_legal Q),?_,?_⟩
  · have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (internal P) (internal Q))
    rw [Nat.cast_add] at h
    linarith only [h,internal_card_bound pdis pcap,internal_card_bound qdis qcap]
  · intro v
    unfold forcedDegree
    rw [filter_union]
    exact (card_union_le _ _).trans (by
      have l := internal_degree_bound pdis pcap v
      have r := internal_degree_bound qdis qcap v
      unfold forcedDegree at l r
      omega)

end Response.Zigzag.Replica.FibreRepair
