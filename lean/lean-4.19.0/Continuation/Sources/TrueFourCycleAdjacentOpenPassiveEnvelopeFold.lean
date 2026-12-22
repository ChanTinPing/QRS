module

-- Source-only: actual mask plus one common absolute envelope in both passive orientations.
public import TrueFourCycleAdjacentOpenPassiveL1Debt
public import TrueFourCycleAdjacentOpenEndpointCharges
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def adjacentOpenKeepFourth {n : ℕ} (G : Graph) (d : Fin n) (w : AdjacentWedgeKey n) : Prop :=
  d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask G w d

def adjacentOpenPassiveEnvelope {n : ℕ} (G : Graph) (ξ : ℝ) (i j : Fin n) : ℝ :=
  ξ+(if edge i.val j.val∈G then 1 else 0)

theorem adjacent_open_passive_two_row_to_l1 {n : ℕ}
    (G : Graph) (H : Fin n→Finset (Fin n)) (hSym : ∀ v c,c∈H v↔v∈H c)
    (K : AdjacentWedgeKey n→ℝ) (L B : Fin n→Fin n→ℝ) (D R S ξ : ℝ)
    (hD : ∀ c,((H c).card:ℝ)≤D) (hR : 0≤R) (hS : 0≤S) (hξ : 0≤ξ)
    (hL : ∀ i j,|L i j|≤adjacentOpenPassiveEnvelope G ξ i j)
    (hB : ∀ i j,|B i j|≤adjacentOpenPassiveEnvelope G ξ i j)
    (hZero : ∀ rev : Bool,∀ w,w.c∉H w.v→K (if rev then adjacentOpenSwap n w else w)=0)
    (hAll : ∀ rev : Bool,∀ v c d : Fin n,c∈H v→
      (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>
        let q := if rev then adjacentOpenSwap n w else w
        if adjacentOpenKeepFourth G d q then |K q| else 0) v a c)≤R)
    (hTarget : ∀ rev : Bool,∀ v c d : Fin n,c∈H v→
      (∑ a : Fin n,adjacentOpenDenseWedge (fun w=>
        let q := if rev then adjacentOpenSwap n w else w
        if adjacentOpenKeepFourth G d q ∧ edge d.val w.a.val∈G then |K q| else 0) v a c)≤S) :
    (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
      if nativeAdjacentOpenMask G w d then |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)
      ≤2*(D*(ξ*R+S))*(∑ x,∑ y,|L x y-B x y|) := by
  let E := adjacentOpenPassiveEnvelope (n:=n) G ξ
  let U := D*(ξ*R+S)
  have hRow (rev : Bool) (c d : Fin n) :
      (∑ w : AdjacentWedgeKey n,
        if w.c=c ∧ adjacentOpenKeepFourth G d (if rev then adjacentOpenSwap n w else w) then
          |K (if rev then adjacentOpenSwap n w else w)| * E d w.a else 0)≤U := by
    refine adjacent_open_endpoint_right_weighted_charge
      (fun w=>K (if rev then adjacentOpenSwap n w else w))
      (fun w=>adjacentOpenKeepFourth G d (if rev then adjacentOpenSwap n w else w))
      H hSym c (E d) (fun u=>edge d.val u.val∈G) D R S ξ (hD c) hR hS hξ ?_ ?_ ?_ ?_
    · intro u
      unfold E adjacentOpenPassiveEnvelope
      by_cases hM : edge d.val u.val∈G <;> simp [hM]
    · exact hZero rev
    · exact fun v hv=>hAll rev v c d hv
    · intro v hv
      refine le_of_eq_of_le ?_ (hTarget rev v c d hv)
      refine Finset.sum_congr rfl fun a _=>?_
      apply congrArg (fun f=>adjacentOpenDenseWedge f v a c)
      funext w
      dsimp only
      split_ifs <;> rfl
  have hRight (c d : Fin n) : (∑ w : AdjacentWedgeKey n,if w.c=c ∧
      d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask G w d then |K w| * E d w.a else 0)≤U := by
    simpa only [Bool.false_eq_true,ite_false,adjacentOpenKeepFourth] using hRow false c d
  have hLeft (a d : Fin n) : (∑ w : AdjacentWedgeKey n,if w.a=a ∧
      d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask G w d then |K w| * E w.c d else 0)≤U := by
    let F (w : AdjacentWedgeKey n) := if adjacentOpenKeepFourth G d w then |K w| * E w.c d else 0
    have hFold : (∑ w : AdjacentWedgeKey n,if w.a=a ∧
        d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask G w d then |K w| * E w.c d else 0)=
        ∑ w : AdjacentWedgeKey n,if w.a=a then F w else 0 := by
      apply sum_congr rfl
      intro w _
      by_cases hw : w.a=a <;> simp [F,hw,adjacentOpenKeepFourth]
    rw [hFold,adjacent_open_endpoint_charge_reverse]
    refine le_trans (le_of_eq ?_) (hRow true a d)
    apply sum_congr rfl
    intro w _
    have hSwap : (adjacentOpenSwap n w).c=w.a := rfl
    have hE : E w.a d=E d w.a := by unfold E adjacentOpenPassiveEnvelope; rw [edge_comm]
    by_cases hw : w.c=a <;> simp [F,hw,hSwap,hE]
  have h := adjacent_open_native_passive_debt_of_target_rows G K L B E U U hL hB hRight hLeft
  exact h.trans_eq (by unfold U;ring)

#print axioms adjacent_open_passive_two_row_to_l1
end
end JSP960.TrueFourCycle
