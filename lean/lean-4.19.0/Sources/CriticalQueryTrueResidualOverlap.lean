module

public import CriticalQueryTrueResidualCenter
public import CriticalQueryTrueResidualCommonHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def residualOvercount (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V) : ℕ :=
  (∑ y∈P,(hostHits G y (neighbors G x)).card)-
    ((neighbors G x)∩neighborUnion G univ P).card

theorem residualOvercount_point_triples (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (x : V) :
    residualOvercount G P x ≤ ∑ z∈neighbors G x,(hostHits G z P).card.choose 2 := by
  unfold residualOvercount
  rw [←twoStep_incidence G (neighbors G x) P]
  exact (pair_overcount_le_triples G univ P (neighbors G x) (subset_univ _)).2

theorem residual_total_pairs_of_neighbor_lists
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (B : ℕ)
    (hB : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B) :
    ∑ z,(hostHits G z P).card.choose 2≤P.card.choose 2*B := by
  classical
  have he (z : V) : (hostHits G z P).powersetCard 2=
      (P.powersetCard 2).filter (fun t=>t⊆hostHits G z P) := by
    ext t
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun H=>⟨⟨H.1.trans (filter_subset _ _),H.2⟩,H.1⟩,fun H=>⟨H.2,H.1.2⟩⟩
  simp_rw [←card_powersetCard,he,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ t∈P.powersetCard 2,(univ.filter (fun z=>t⊆hostHits G z P)).card := by
      simp_rw [card_filter]
    _ ≤ ∑ t∈P.powersetCard 2,B := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hT,hCard⟩ := mem_powersetCard.mp ht
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hCard
      have hSub : (univ.filter (fun z=>({x,y}:Finset V)⊆hostHits G z P))⊆hostHits G x (neighbors G y) := by
        intro z hz
        have H := (mem_filter.mp hz).2
        have hX : x∈hostHits G z P := H (mem_insert_self ..)
        have hY : y∈hostHits G z P := H (by simp)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hY).2.symm⟩,(mem_filter.mp hX).2.symm⟩
      exact (card_le_card hSub).trans (hB x y hxy)
    _ = _ := by simp [sum_const,nsmul_eq_mul]

/-- Squared pair-overcount payment at the genuine late hole, uniform
over the processed set. Each triple overcount is paid by a pair of
processed anchors with at most B common neighbors. The processed set
does not have to be independently selected. -/
theorem residual_overcount_square_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (U P : Finset V) (Δ B : ℕ)
    (hU : Disjoint U P) (hΔ : ∀ x,(neighbors G x).card≤Δ)
    (hB : ∀ x y,x≠y → (hostHits G x (neighbors G y)).card≤B) :
    ∑ x∈U,(residualOvercount G P x)^2≤P.card*B*(Δ*(P.card.choose 2*B)) := by
  classical
  let t z := (hostHits G z P).card.choose 2
  have hTotal : ∑ x∈U,residualOvercount G P x≤Δ*(P.card.choose 2*B) := by
    apply (sum_le_sum (s:=U) (fun x _=>residualOvercount_point_triples G P x)).trans
    change (∑ x∈U,∑ z∈neighbors G x,t z)≤_
    have he (x : V) : ∑ z∈neighbors G x,t z=∑ z,if G.Adj x z then t z else 0 := by
      unfold neighbors hostHits
      rw [sum_filter]
    simp_rw [he]
    rw [sum_comm]
    calc
      _ = ∑ z,(hostHits G z U).card*t z := by
        apply sum_congr rfl
        intro z hz
        simp_rw [G.adj_comm _ z]
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        rfl
      _ ≤ Δ*(∑ z,t z) := by
        rw [mul_sum]
        apply sum_le_sum
        intro z _
        apply Nat.mul_le_mul_right
        exact (card_le_card (filter_subset_filter _ (subset_univ U))).trans (hΔ z)
      _ ≤ _ := Nat.mul_le_mul_left _ (residual_total_pairs_of_neighbor_lists G P B hB)
  have hMax (x : V) (hx : x∈U) : residualOvercount G P x≤P.card*B := by
    unfold residualOvercount
    refine (Nat.sub_le ..).trans ?_
    exact (sum_le_sum fun y hy=>hB y x (fun H=>disjoint_left.mp hU hx (H ▸ hy))).trans_eq
      (by simp [sum_const,nsmul_eq_mul])
  calc
    _ ≤ ∑ x∈U,(P.card*B)*residualOvercount G P x :=
      sum_le_sum (fun x hx => by rw [pow_two]; exact Nat.mul_le_mul_right _ (hMax x hx))
    _ ≤ _ := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ hTotal

end
end JSP960.CriticalQuery.FixedSample
