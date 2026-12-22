module

public import CriticalQueryTrueResidualWalks
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

def residualSimpleThreePaths (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) : ℝ :=
  if x=z then 0 else ∑ u∈(neighbors G z).erase x,
    ((hostHits G u (neighbors G x)).erase z).card

omit [DecidableEq V] in
theorem residualThreeWalks_self_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (x : V) : residualThreeWalks G x x=0 := by
  classical
  unfold residualThreeWalks
  apply sum_eq_zero
  intro u hu
  have hAdj := (mem_filter.mp hu).2
  have hE : hostHits G u (neighbors G x)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact hTF x u v hAdj (mem_filter.mp h1).2 h2
  simp [residualRawTwoWalks,hE]

theorem residualThreeWalks_simple_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (x z : V) :
    residualThreeWalks G x z≤residualSimpleThreePaths G x z+
      (if G.Adj x z then degreeReal G x+degreeReal G z else 0) := by
  classical
  by_cases hXZ : x=z
  · subst z
    rw [residualThreeWalks_self_zero G hTF x]
    simp [residualSimpleThreePaths]
  unfold residualThreeWalks residualSimpleThreePaths
  rw [ite_eq_right hXZ]
  let C := (neighbors G z).erase x
  let H (u : V) := hostHits G u (neighbors G x)
  let A (u : V) : ℝ := ((H u).erase z).card
  have hE : z∉neighbors G x↔¬G.Adj x z := by simp [neighbors,hostHits]
  have hEX : x∈neighbors G z↔G.Adj x z := by simp [neighbors,hostHits,G.adj_comm z x]
  by_cases hEdge : G.Adj x z
  · rw [ite_eq_left hEdge]
    have hX := hEX.mpr hEdge
    have hS : (∑ u∈neighbors G z,residualRawTwoWalks G u x)=
      (∑ u∈C,residualRawTwoWalks G u x)+degreeReal G x := by
      rw [←sum_erase_add _ _ hX]
      change _+residualRawTwoWalks G x x=_+_
      have h := show hostHits G x (neighbors G x)=neighbors G x by
        ext v
        simp [hostHits,neighbors]
      simp [residualRawTwoWalks,degreeReal,h,C]
    rw [hS]
    have hU (u : V) : residualRawTwoWalks G u x≤A u+1 := by
      have hC : (H u).card≤((H u).erase z).card+1 := by
        by_cases h : z∈H u
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      change ((H u).card:ℝ)≤(((H u).erase z).card:ℝ)+1
      exact_mod_cast hC
    have hP := sum_le_sum (s:=C) (fun u _=>hU u)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hP
    have hC : (C.card:ℝ)≤degreeReal G z := by
      change (C.card:ℝ)≤((neighbors G z).card:ℝ)
      exact_mod_cast card_le_card (erase_subset x (neighbors G z))
    change _≤(∑ u∈C,A u)+_
    linarith only [hP,hC]
  · rw [ite_eq_right hEdge]
    have hX : x∉neighbors G z := hEdge ∘ hEX.mp
    have hZ (u : V) : z∉H u := fun h => hE.mpr hEdge (mem_filter.mp h).1
    have hU (u : V) : A u=residualRawTwoWalks G u x := by
      unfold A residualRawTwoWalks
      rw [erase_eq_of_notMem (hZ u)]
    change _≤(∑ u∈C,A u)+_
    simp only [hU,add_zero,C,erase_eq_of_notMem hX,le_refl]

theorem residual_four_walk_from_simple_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (D ε X B : ℝ) (hD : 0≤D) (hε : 0≤ε) (hX : 0≤X)
    (hDeg : ∀ v,degreeReal G v≤(1+ε)*D)
    (hCodeg : ∀ x y,x≠y→ residualRawTwoWalks G x y≤B)
    (hSimple : ∀ x y,residualSimpleThreePaths G x y≤X) :
    ∀ x y,x≠y→ residualColumnGram (residualRawTwoWalks G) x y≤
      (1+ε)*D*X+B*(2*(1+ε)*D) := by
  apply residual_four_walk_upper_from_three G D ε X B hD hε hX hDeg hCodeg
  intro x z
  refine (residualThreeWalks_simple_bound G hTF x z).trans (add_le_add (hSimple x z) ?_)
  split
  · have hx := hDeg x
    have hz := hDeg z
    linarith only [hx,hz]
  · rfl

end
end JSP960.CriticalQuery.FixedSample
