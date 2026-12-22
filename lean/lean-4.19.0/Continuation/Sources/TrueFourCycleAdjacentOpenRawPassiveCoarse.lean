module

-- Source-only: the smaller raw-to-ODE error needs no rare fourth-label charge.
public import TrueFourCycleAdjacentOpenPassiveEnvelopeFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- Distinguish the raw-to-reference error from the reference-to-private
error. For the former, the mask can be dropped in the upper payment:
no triple-neighbour or nominated position restriction is needed. -/
theorem adjacent_open_raw_passive_coarse_l1 {n : ℕ}
    (G : Graph) (H : Fin n → Finset (Fin n)) (hSym : ∀ v c, c∈H v ↔ v∈H c)
    (K : AdjacentWedgeKey n → ℝ) (L Z : Fin n → Fin n → ℝ) (D R : ℝ)
    (hD : ∀ c, ((H c).card:ℝ)≤D) (hR : 0≤R)
    (hL : ∀ i j, |L i j|≤1) (hZ : ∀ i j, |Z i j|≤1)
    (hZero : ∀ rev : Bool, ∀ w, w.c∉H w.v → K (if rev then adjacentOpenSwap n w else w)=0)
    (hFull : ∀ rev : Bool, ∀ v c : Fin n, c∈H v →
      (∑ a : Fin n, adjacentOpenDenseWedge (fun w=>
        |K (if rev then adjacentOpenSwap n w else w)|) v a c) ≤ R) :
    (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
      if nativeAdjacentOpenMask G w d then |K w*(L w.c d*L d w.a-Z w.c d*Z d w.a)| else 0)
      ≤ 4*D*R*(∑ x,∑ y,|L x y-Z x y|) := by
  have hE (i j : Fin n) : 1≤adjacentOpenPassiveEnvelope G 1 i j := by
    unfold adjacentOpenPassiveEnvelope
    exact le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)
  have hAll (rev : Bool) (v c d : Fin n) (hv : c∈H v) :
      (∑ a : Fin n, adjacentOpenDenseWedge (fun w=>
        let q := if rev then adjacentOpenSwap n w else w
        if adjacentOpenKeepFourth G d q then |K q| else 0) v a c) ≤ R := by
    refine (Finset.sum_le_sum (fun a _=>?_)).trans (hFull rev v c hv)
    unfold adjacentOpenDenseWedge
    split
    · rename_i hh
      let w : AdjacentWedgeKey n := ⟨(v,a,c),hh⟩
      let q := if rev then adjacentOpenSwap n w else w
      change (if adjacentOpenKeepFourth G d q then |K q| else 0) ≤ |K q|
      by_cases he : adjacentOpenKeepFourth G d q
      · rw [ite_eq_left he]
      · rw [ite_eq_right he]
        exact abs_nonneg _
    · exact le_rfl
  have hTarget (rev : Bool) (v c d : Fin n) (hv : c∈H v) :
      (∑ a : Fin n, adjacentOpenDenseWedge (fun w=>
        let q := if rev then adjacentOpenSwap n w else w
        if adjacentOpenKeepFourth G d q ∧ edge d.val w.a.val∈G then |K q| else 0) v a c) ≤ R := by
    refine (Finset.sum_le_sum (fun a _=>?_)).trans (hAll rev v c d hv)
    unfold adjacentOpenDenseWedge
    split
    · rename_i hh
      let w : AdjacentWedgeKey n := ⟨(v,a,c),hh⟩
      let q := if rev then adjacentOpenSwap n w else w
      change (if adjacentOpenKeepFourth G d q ∧ edge d.val w.a.val∈G then |K q| else 0) ≤
        if adjacentOpenKeepFourth G d q then |K q| else 0
      by_cases he : adjacentOpenKeepFourth G d q
      · by_cases ha : edge d.val w.a.val∈G
        · rw [ite_eq_left ⟨he,ha⟩,ite_eq_left he]
        · rw [ite_eq_right (fun h=>ha h.2),ite_eq_left he]
          exact abs_nonneg _
      · rw [ite_eq_right (fun h=>he h.1),ite_eq_right he]
    · exact le_rfl
  have h := adjacent_open_passive_two_row_to_l1 G H hSym K L Z D R R 1
    hD hR hR zero_le_one (fun i j=>(hL i j).trans (hE i j))
    (fun i j=>(hZ i j).trans (hE i j)) hZero hAll hTarget
  refine h.trans_eq ?_
  ring

/-- D is the actual maximum degree at the thin cut; any near-unit
physical free-row envelope R≤n^.01 is enough for this part of the split. -/
theorem adjacent_open_raw_passive_coarse_numeric {N D R X Z : ℝ}
    (hN : 1≤N) (_hD₀ : 0≤D) (hR₀ : 0≤R) (hX₀ : 0≤X)
    (hD : D≤N^(51/100:ℝ)) (hR : R≤N^(1/100:ℝ)) (hX : X≤N^(1/1000+7/8:ℝ))
    (hZ : Z≤4*D*R*X) :
    Z≤4*N^(349/250:ℝ) := by
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have h := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤4)) hR hR₀ (by positivity))
    hX hX₀ (by positivity)
  refine hZ.trans (h.trans_eq ?_)
  calc
    _ = 4*(N^(51/100:ℝ)*N^(1/100:ℝ)*N^(1/1000+7/8:ℝ)) := by ring
    _ = _ := by
      rw [←Real.rpow_add hN₀,←Real.rpow_add hN₀]
      congr 2
      ring

#print axioms adjacent_open_raw_passive_coarse_l1
#print axioms adjacent_open_raw_passive_coarse_numeric
end
end JSP960.TrueFourCycle
