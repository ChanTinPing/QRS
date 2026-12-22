module

public import CriticalQueryIsolatedRoleTriple
@[expose] public section

/-! The raw and genuine rate for an actual deep FIFO candidate differ
only by the earlier processed triple-codegree bill and the two explicit
denominators. There is no forced-root residual in this geometry. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_deep_fresh_to_raw_candidate_rate
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {K : ℕ}
    (C : TrueChronology G univ S K) (i : ℕ) (hi : i≤K) (x y : V)
    (hx : x∈(C.state i).queue.current) (hDeep : 2≤(C.state i).queue.generation)
    (hne : x≠y) (D : ℝ) (hD : 0<D)
    (hm : 0<(hostHits G x (C.state i).unseen).card) :
    let F := hostHits G x (C.state i).unseen
    let m := (F.card:ℝ)
    |((F∩neighbors G y).card:ℝ)/m-codegreeOff G x y/D| ≤
      (∑ z∈(C.state i).processed,(tripleCodegree G x y z:ℝ))/m+
        codegreeOff G x y*|D-m|/(D*m) := by
  dsimp only
  let F := hostHits G x (C.state i).unseen
  let G0 := neighbors G x∩neighbors G y
  have hSub : F∩neighbors G y⊆G0 := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h1).2⟩,h2⟩
  have he : codegreeOff G x y=(G0.card:ℝ) := by
    have hEq : hostHits G x (neighbors G y)=G0 := by
      ext z
      simp only [G0,hostHits,neighbors,mem_filter,mem_univ,true_and,mem_inter]
      tauto
    simp only [codegreeOff,ite_eq_right hne,hEq]
  have hRoots := actual_deep_parent_avoids_forced_roots G C (subset_univ _) i hi x hx hDeep
  have hDisj : Disjoint G0 (C.state i).roots := hRoots.mono_left inter_subset_left
  have hLoss := exact_fresh_codegree_loss G (C.state i).processed (C.state i).roots x y hDisj
  dsimp only at hLoss
  rw [←C.population i hi] at hLoss
  have hRate := exact_fresh_to_raw_rate (G0.card:ℝ) ((F∩neighbors G y).card:ℝ) D (F.card:ℝ)
    (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hSub)) hD (Nat.cast_pos.mpr hm)
  rw [he]
  apply hRate.trans
  exact add_le_add_left (div_le_div_of_nonneg_right hLoss (Nat.cast_nonneg _)) _

#print axioms actual_deep_fresh_to_raw_candidate_rate
end
end JSP960.CriticalQuery.FixedSample
