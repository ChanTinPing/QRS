module

public import ZigzagTransNet
@[expose] public section

/-! The paired forcing charge uses a single deterministic collision
estimate for the union of two partitions. Local weighted errors can
be tested separately for each placement. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {P Q : Finset (Block n)} {V V' : Block n} {k' : ℕ}

theorem union_sum {I : Type} [DecidableEq I] (A B : Finset I) (v : I → ℝ) (hn : ∀ i, 0 ≤ v i) :
    ∑ i ∈ A ∪ B, v i ≤ (∑ i ∈ A, v i) + ∑ i ∈ B, v i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hn _)

theorem collision_two (hp : P ∈ parts V b k) (hq : Q ∈ parts V' b k')
    (hf : E ⊆ internal P) (hg : F ⊆ internal Q)
    (hk : k ≤ n) (hk' : k' ≤ n) (hb : 4 ≤ b) (hn : b ≤ n) {e : Pair n} (he : e ∈ ER.pairs n) :
    ∑ f ∈ (E ∪ F).erase e, fixed b (ends e ∪ ends f) ≤ 2*risk n b := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (collision hp hf hk hb hn he) (collision hq hg hk' hb hn he))
  rw [show (E ∪ F).erase e = E.erase e ∪ F.erase e by ext; simp; tauto]
  exact union_sum _ _ _ fun _ => by unfold fixed; positivity

theorem budget_two (hp : P ∈ parts V b k) (hq : Q ∈ parts V' b k')
    (hf : E ⊆ internal P) (hg : F ⊆ internal Q)
    (hk : k ≤ n) (hk' : k' ≤ n) (hb : 4 ≤ b) (hn : b ≤ n)
    (hd : Disjoint (E ∪ F) (Zigzag.holes Y)) :
    (E ∪ F).card * Uniform.intensity n b ≤ Hazard.budget Y (E ∪ F) +
      ((E ∪ F) ∪ Zigzag.holes Y).card * (2*risk n b) := by
  have hh := union_subset (hf.trans (internal_pairs _)) (hg.trans (internal_pairs _))
  rw [← total_count (by omega : 2 ≤ b) hn hh]
  have hx := sum_le_sum (s := univ) (fun s _ => separate hd s)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at hx
  refine le_trans (div_le_div_of_nonneg_right hx (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl ?_
  unfold Hazard.cross
  rw [sum_comm,sum_div,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e he
  rw [sum_comm,sum_div]
  refine le_trans ?_ (collision_two hp hq hf hg hk hk' hb hn ((union_subset hh (holes_pairs Y)) he))
  apply sum_le_sum
  intro f _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem budget_le (hb : 2 ≤ b) (hn : b ≤ n) (sub : F ⊆ ER.pairs n) (Y : Finset (Label n b)) :
    Hazard.budget Y F ≤ F.card * Uniform.intensity n b := by
  rw [← total_count hb hn sub,budget_eq,sum_div]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (generic Y F))
    fun _ _ _ => by unfold countPair; positivity)
  exact sum_le_sum fun s hs => by rw [countPair,(mem_filter.mp hs).2.2,Nat.cast_one,fair]

theorem active_union (Y : Finset (Label n b)) (E F : ER.Edges n) :
    activatedDirt Y (E ∪ F) ≤ activatedDirt Y E + activatedDirt Y F := by
  have eq : activeList Y (E ∪ F) = activeList Y E ∪ activeList Y F := by
    ext; simp [activeList]; tauto
  rw [activatedDirt,eq]
  exact union_sum _ _ _ (dirty_nn _)

theorem generic_union (Y : Finset (Label n b)) (E F : ER.Edges n) :
    rowsCost Y (E ∪ F) ≤ rowsCost Y E + rowsCost Y F := by
  have sub : generic Y (E ∪ F) ⊆ generic Y E ∪ generic Y F := by
    intro s hs
    obtain ⟨_,h,hc⟩ := mem_filter.mp hs
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside s.val ∩ (E ∪ F)).card by omega)
    obtain ⟨he,hm⟩ := mem_inter.mp he
    have useful (A : ER.Edges n) (ha : A ⊆ E ∪ F) (he' : e ∈ A) : s ∈ generic Y A := by
      have p := card_pos.mpr (show (inside s.val ∩ A).Nonempty from ⟨e,mem_inter.mpr ⟨he,he'⟩⟩)
      have u : (inside s.val ∩ A).card ≤ 1 :=
        (card_le_card (inter_subset_inter Subset.rfl ha)).trans hc.le
      exact mem_filter.mpr ⟨mem_univ _,h,by omega⟩
    exact mem_union.mpr ((mem_union.mp hm).imp (useful _ subset_union_left)
      (useful _ subset_union_right))
  exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => row_nn _ _).trans
    (union_sum _ _ _ (row_nn _))
#print axioms budget_two

end Response.Zigzag.Replica.FibreRepair.Transition
end
