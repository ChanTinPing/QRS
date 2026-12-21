module

public import BookPrivateCavitySameMStaticComponentSplit
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Classical Filter
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def forcedPathCount (A : V→V→Bool) (l : ℕ) : ℝ :=
  ∑ u,∑ v,((allSimpleXorPaths A u v l).card:ℝ)

noncomputable def lengthTwoFreshCentered (A : V→V→Bool) (m : ℝ) : ℝ :=
  ∑ u,∑ v,∑ w∈allSimpleXorPaths A u v 2,
    (exteriorOtherWitnesses A u v (w.headD u) (w.getLastD v) (middleTipDefault u w)-m)

noncomputable def longFinitePathCentered (A : V→V→Bool) (m : ℝ) (r : ℕ) : ℝ :=
  ∑ u,∑ v,∑ l∈Finset.Icc 3 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w

noncomputable def physicalCrossTotal (A : V→V→Bool) (m : ℝ) (comp : V→V→V→V) : ℝ :=
  ∑ u,∑ v,∑ z∈crossTipPairs A u v (comp u v),globalTipWeight A u v m z

noncomputable def physicalNearDuplicates (A : V→V→Bool) (m : ℝ) (r : ℕ) : ℝ :=
  ∑ u,∑ v,nearPairDuplicateMass A u v m r

noncomputable def physicalFarWeights (A : V→V→Bool) (m : ℝ) (r : ℕ) (comp : V→V→V→V) : ℝ :=
  ∑ u,∑ v,∑ z∈withinTipPairs A u v (comp u v)\xorNearPairs A u v r, |globalTipWeight A u v m z|

theorem physical_Ball_four_error (A : V→V→Bool) (m : ℝ) (r : ℕ) (hr : 2≤r)
    (comp : V→V→V→V)
    (hComp : ∀u v x y,y∈xorNeighborhood A u v x→comp u v x=comp u v y)
    (hTri : Reservoir.triangleFreeBool A) (hSym : ∀x y,A x y=A y x) (hZ : ∀x,A x x=false) :
    |orderedColorKernel (edgeWeight A) (fun u v x y=>tipPairWeight A m u v x y)-
      (m*forcedPathCount A 1+forcedPathCount A 2)| ≤
      physicalNearDuplicates A m r + physicalFarWeights A m r comp +
      |physicalCrossTotal A m comp| + |lengthTwoFreshCentered A m| +
      |longFinitePathCentered A m r| := by
  let Within := ∑ u,∑ v,∑ z∈withinTipPairs A u v (comp u v),globalTipWeight A u v m z
  let Paths := ∑ u,∑ v,∑ l∈Finset.Icc 1 r,∑ w∈allSimpleXorPaths A u v l,orderedXorPathWeight A u v m w
  have hSub : (Finset.Icc 1 r) = insert 1 (insert 2 (Finset.Icc 3 r)) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hPath : Paths = m*forcedPathCount A 1+forcedPathCount A 2+lengthTwoFreshCentered A m+
      longFinitePathCentered A m r := by
    unfold Paths
    simp_rw [hSub,Finset.sum_insert (by simp : 1∉insert 2 (Finset.Icc 3 r)),
      Finset.sum_insert (by simp : 2∉Finset.Icc 3 r),
      xorPath_length_one_sum A _ _ m hTri,
      xorPath_length_two_sum A _ _ m hTri hSym hZ,Finset.sum_add_distrib]
    unfold forcedPathCount lengthTwoFreshCentered longFinitePathCentered
    simp_rw [←Finset.sum_mul]
    ring
  have hWithin : |Within-Paths|≤physicalNearDuplicates A m r+physicalFarWeights A m r comp := by
    unfold Within Paths
    simp_rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold physicalNearDuplicates physicalFarWeights
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [←Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    exact path_near_within_error A u v m r (comp u v) (hComp u v)
  rw [fullColor_pair_split A m comp]
  change |Within+physicalCrossTotal A m comp-
      (m*forcedPathCount A 1+forcedPathCount A 2)|≤_
  rw [show Within+physicalCrossTotal A m comp-(m*forcedPathCount A 1+forcedPathCount A 2)=
    (((Within-Paths)+physicalCrossTotal A m comp)+lengthTwoFreshCentered A m)+longFinitePathCentered A m r by
      rw [hPath]; ring]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  exact (abs_add_le _ _).trans (add_le_add_right hWithin _)

end JSP960.BookPrivateCavity.SameM

