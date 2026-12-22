module

public import CriticalQueryTrueFactorialMoments
public import CriticalQueryCodegreeCentering
public import CriticalQueryTrueFIFOTranscript
@[expose] public section

/-!
# Actual third overlap charge for the processed-parent drift
This is an old–old triple, not the active FIFO surplus intensity. Its
cumulative weighted size can be bounded by each host point's first three
discovery moments, stopping before that point's own parent batch. No
mixing claim about adaptively selected processed labels is needed.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem processed_triples_growth (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D : Finset V) (x : V) (hx : x∉D) :
    (∑ w∈P, ((hostHits G w (insert x D)).card.choose 3:ℝ)) =
      (∑ w∈P, ((hostHits G w D).card.choose 3:ℝ)) +
      ∑ w∈hostHits G x P, ((hostHits G w D).card.choose 2:ℝ) := by
  rw [hostHits,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  by_cases h : G.Adj x w
  · have he : hostHits G w (insert x D)=insert x (hostHits G w D) := by
      ext z
      simp only [hostHits,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hz,hh⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz,hh⟩
      · rintro (rfl | ⟨hz,hh⟩)
        · exact ⟨Or.inl rfl,h.symm⟩
        · exact ⟨Or.inr hz,hh⟩
    have hxF : x∉hostHits G w D := fun h => hx (mem_filter.mp h).1
    rw [he,card_insert_of_notMem hxF,
      ite_eq_left h,Nat.choose_succ_succ,Nat.cast_add]
    ring
  · have he : hostHits G w (insert x D)=hostHits G w D := by
      ext z
      simp only [hostHits,mem_filter,mem_insert]
      constructor
      · rintro ⟨rfl | hz,hh⟩
        · exact (h hh.symm).elim
        · exact ⟨hz,hh⟩
      · rintro ⟨hz,hh⟩
        exact ⟨Or.inr hz,hh⟩
    rw [he,ite_eq_right h,add_zero]

/-- Every unordered triple of already processed vertices is charged
exactly once, when its last parent is processed. -/
theorem processed_triple_exact_old_charge (G : SimpleGraph V) [DecidableRel G.Adj]
    (C D : Finset V) :
    2*(∑ w∈C, ((hostHits G w D).card.choose 2:ℝ)) =
      (∑ xy∈D.offDiag, ((hostHits G xy.1 C ∩ hostHits G xy.2 C).card:ℝ)) := by
  rw [mul_sum]
  have hh (w : V) : 2*((hostHits G w D).card.choose 2:ℝ) =
      ((hostHits G w D).offDiag.card:ℝ) := by
    rw [offDiag_card_eq_twice_choose,Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [hh]
  have h1 (w : V) : (hostHits G w D).offDiag =
      D.offDiag.filter (fun xy => G.Adj xy.1 w ∧ G.Adj xy.2 w) := by
    ext xy
    simp only [mem_offDiag,mem_filter,hostHits]
    constructor
    · exact fun h => ⟨⟨h.1.1,h.2.1.1,h.2.2⟩,h.1.2.symm,h.2.1.2.symm⟩
    · exact fun h => ⟨⟨h.1.1,h.2.1.symm⟩,⟨h.1.2.1,h.2.2.symm⟩,h.1.2.2⟩
  simp_rw [h1,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro xy _
  have he : hostHits G xy.1 C∩hostHits G xy.2 C =
      C.filter (fun w => G.Adj xy.1 w ∧ G.Adj xy.2 w) := by
    ext w
    simp only [hostHits,mem_inter,mem_filter]
    tauto
  simp only [he,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

theorem true_neighbor_arrival_factorial_cap [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (x w : V) (hxw : x≠w) (B : ℝ) 
    (hcode : codegreeOff G x w≤B) (k j : ℕ) (hk : k≤U.card) :
    let F := hostHits G x U ∩ neighbors G w
    let q : ℝ := (k:ℝ)/U.card
    sliceMean U k (fun S => ((S∩F).card.choose j:ℝ))≤(B*q)^j/(j.factorial:ℝ) := by
  dsimp only
  let F := hostHits G x U∩neighbors G w
  have hFU : F⊆U := inter_subset_left.trans (filter_subset _ _)
  have he : F⊆hostHits G x (neighbors G w) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
  have hF : (F.card:ℝ)≤B := by
    rw [codegreeOff,ite_eq_right hxw] at hcode
    exact (by exact_mod_cast card_le_card he : (F.card:ℝ)≤_).trans hcode
  have hq : 0≤(k:ℝ)/U.card := by positivity
  apply (true_hypergeom_factorial_cap U F k j hFU hk).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hF hq) j) (by positivity)

#print axioms processed_triples_growth
#print axioms processed_triple_exact_old_charge
#print axioms true_neighbor_arrival_factorial_cap
end
end JSP960.CriticalQuery.FixedSample
