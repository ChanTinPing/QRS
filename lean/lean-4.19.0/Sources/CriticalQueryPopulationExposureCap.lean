module

public import CriticalQueryActualOldSquareBill
@[expose] public section

/-!
# Coarse true-population depletion bound for the cancellation term
The actual denominator loses a union of earlier neighborhoods, not the
sum of their degrees. Pair overlaps plus the known forced roots pay the
whole discrepancy without any independence assumption.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem neighborhood_union_sub (G : SimpleGraph V) [DecidableRel G.Adj] (P D : Finset V) :
    neighborUnion G P D⊆P := by
  intro w hw
  obtain ⟨x,hx,ha⟩ := mem_biUnion.mp hw
  exact (mem_filter.mp ha).1

theorem finite_neighborhood_union_error (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (B : ℝ) (hB0 : 0≤B)
    (hB : ∀ x y,x≠y→codegreeOff G y x≤B) :
    |((P.card-(actualUnseen G P D R).card:ℕ):ℝ)-
       ∑ x∈D,((hostHits G x P).card:ℝ)| ≤ (D.card:ℝ)^2*B/2+(R.card:ℝ) := by
  let A := neighborUnion G P D
  let E := P.card-(actualUnseen G P D R).card
  let L := ∑ x∈D,(hostHits G x P).card
  have hA : A⊆P := neighborhood_union_sub G P D
  have hLa : A.card≤L := card_biUnion_le
  have hE : E=(P∩(R∪A)).card := by
    let F := P∩(R∪A)
    have hp : P\F = actualUnseen G P D R := by
      ext x
      simp only [actualUnseen,neighborUnion, F, A, mem_sdiff,mem_inter]
      tauto
    change P.card-(actualUnseen G P D R).card=F.card
    rw [←hp,card_sdiff_of_subset (show F⊆P from inter_subset_left)]
    exact Nat.sub_sub_self (card_le_card (show F⊆P from inter_subset_left))
  have hx1 : A.card≤E := by
    rw [hE]
    exact card_le_card fun x hx=>mem_inter.mpr ⟨hA hx,mem_union_right _ hx⟩
  have hx2 : E≤A.card+R.card := by
    rw [hE]
    exact (card_le_card inter_subset_right).trans ((card_union_le _ _).trans_eq (Nat.add_comm _ _))
  have hO := actual_pair_overcount_le_ordered_triples G P D P Subset.rfl
  rw [inter_eq_right.mpr hA, twoStep_incidence G P D] at hO
  have h2 : 2*((L-A.card:ℕ):ℝ) ≤
      ∑ yz∈D.offDiag,((hostHits G yz.1 P∩hostHits G yz.2 P).card:ℝ) := by
    exact_mod_cast hO
  have hScore (yz : V×V) (hyz : yz∈D.offDiag) :
      ((hostHits G yz.1 P∩hostHits G yz.2 P).card:ℝ)≤B := by
    have hne := (mem_offDiag.mp hyz).2.2
    have hSub : hostHits G yz.1 P∩hostHits G yz.2 P⊆hostHits G yz.2 (neighbors G yz.1) := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h1).2⟩,(mem_filter.mp h2).2⟩
    exact ((Nat.cast_le (α:=ℝ)).2 (card_le_card hSub)).trans
      (by simpa [codegreeOff,hne.symm] using hB _ _ hne)
  have hD : (D.offDiag.card:ℝ)≤(D.card:ℝ)^2 := by
    have hh : D.offDiag.card≤D.card^2 := by
      rw [offDiag_card,pow_two]
      exact Nat.sub_le _ _
    exact_mod_cast hh
  have h4 : (∑ yz∈D.offDiag,((hostHits G yz.1 P∩hostHits G yz.2 P).card:ℝ))≤
      (D.card:ℝ)^2*B := by
    apply (sum_le_sum hScore).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hD hB0
  have hLow : (A.card:ℝ)≤(E:ℝ) := (Nat.cast_le (α:=ℝ)).2 hx1
  have hHigh : (E:ℝ)≤(A.card:ℝ)+R.card := by exact_mod_cast hx2
  have hLarge : (A.card:ℝ)≤(L:ℝ) := (Nat.cast_le (α:=ℝ)).2 hLa
  rw [Nat.cast_sub hLa] at h2
  change |(E:ℝ)-∑ x∈D,((hostHits G x P).card:ℝ)|≤_
  rw [← Nat.cast_sum]
  change |(E:ℝ)-(L:ℝ)|≤_
  exact abs_le.mpr ⟨by linarith [h2.trans h4, show 0≤(R.card:ℝ) by positivity],
    by linarith [mul_nonneg (sq_nonneg (D.card:ℝ)) hB0]⟩

theorem centered_population_exposure (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D R : Finset V) (B δ d : ℝ) (hB0 : 0≤B)
    (hB : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hD : ∀ x∈D,|((hostHits G x P).card:ℝ)-d|≤δ) :
    |((P.card-(actualUnseen G P D R).card:ℕ):ℝ)-(D.card:ℝ)*d| ≤
      (D.card:ℝ)^2*B/2+(R.card:ℝ)+(D.card:ℝ)*δ := by
  let E := ((P.card-(actualUnseen G P D R).card:ℕ):ℝ)
  let M := ∑ x∈D,((hostHits G x P).card:ℝ)
  have h1 := finite_neighborhood_union_error G P D R B hB0 hB
  have h2 : |M-(D.card:ℝ)*d|≤(D.card:ℝ)*δ := by
    unfold M
    rw [← nsmul_eq_mul,← sum_const,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (by
      have hh := sum_le_sum hD
      rwa [sum_const,nsmul_eq_mul] at hh)
  exact (show |E-(D.card:ℝ)*d|≤|E-M|+|M-(D.card:ℝ)*d| by
    simpa only [sub_add_sub_cancel] using abs_add_le (E-M) (M-(D.card:ℝ)*d)).trans
      (add_le_add h1 h2)

#print axioms centered_population_exposure
end
end JSP960.CriticalQuery.FixedSample
