module

public import TrueFourCycleActualAnchorLink
public import TrueFourCycleNativeLateNamedPivotPhysical
@[expose] public section

/-! Clean open-link uniqueness at the physical one-extra gate.
Given the two ordinary arms and the single nonordinary rim edge,
both the orientation from the two seed colours and the entire
labelled path are forced. In particular a second declared path
cannot be charged to the same ordinary arms plus one extra. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped List
noncomputable section

structure SeedAnchoredRimArm (E : Enrollment) (anchor root tip : ℕ) where
  rest : List ℕ
  simple : (root::rest).Nodup
  edges : (root::rest).IsChain (ordinaryAnchorLink E anchor)
  endAt : (root::rest).getLast?=some tip

private theorem rim_arm_rest_cast {E : Enrollment} {v r t u : ℕ}
    (h : t=u) (A : SeedAnchoredRimArm E v r t) :
    (show SeedAnchoredRimArm E v r u from h ▸ A).rest=A.rest := by cases h; rfl

theorem seed_anchored_rim_arm_unique {E : Enrollment} {v r r' t : ℕ}
    (hV : E.rank v=0) (hR : E.rank r=0) (hR' : E.rank r'=0)
    (A : SeedAnchoredRimArm E v r t) (B : SeedAnchoredRimArm E v r' t) :
    r::A.rest=r'::B.rest :=
  ordinaryAnchorLink_simple_path_unique hV hR hR' A.edges B.edges A.simple B.simple A.endAt B.endAt

structure SeedAnchoredOneExtraPath (E : Enrollment) (anchor left right : ℕ) (rim : Edge) where
  ltip : ℕ
  rtip : ℕ
  rimEdge : edge ltip rtip=rim
  forward : SeedAnchoredRimArm E anchor left ltip
  backward : SeedAnchoredRimArm E anchor right rtip

def SeedAnchoredOneExtraPath.labels {E : Enrollment} {anchor left right : ℕ} {rim : Edge}
    (P : SeedAnchoredOneExtraPath E anchor left right rim) : List ℕ :=
  (left::P.forward.rest)++(right::P.backward.rest).reverse

theorem one_extra_link_orientation_and_labelled_path_are_unique
    {E : Enrollment} {v r s : ℕ} {rim : Edge}
    (hV : E.rank v=0) (hR : E.rank r=0) (hS : E.rank s=0) (hNe : r≠s)
    (A B : SeedAnchoredOneExtraPath E v r s rim) :
    A.ltip=B.ltip ∧ A.rtip=B.rtip ∧ A.labels=B.labels := by
  rcases edge_eq_iff.mp (A.rimEdge.trans B.rimEdge.symm) with he|he
  · obtain ⟨hL,hR'⟩ := he
    have ht := seed_anchored_rim_arm_unique hV hR hR A.forward (hL.symm ▸ B.forward)
    have hs := seed_anchored_rim_arm_unique hV hS hS A.backward (hR'.symm ▸ B.backward)
    have ht' : r::A.forward.rest=r::B.forward.rest := by
      simpa only [rim_arm_rest_cast] using ht
    have hs' : s::A.backward.rest=s::B.backward.rest := by
      simpa only [rim_arm_rest_cast] using hs
    exact ⟨hL,hR',by simp only [SeedAnchoredOneExtraPath.labels,ht',hs']⟩
  · have hU := seed_anchored_rim_arm_unique hV hR hS A.forward (he.1.symm ▸ B.backward)
    exact (hNe (List.cons.inj hU).1).elim

theorem anchored_nonseed_ordinary_path_cannot_join_two_distinct_seed_ports
    {E : Enrollment} {v r t : ℕ} (hV : E.rank v=0)
    (hR : E.rank r=0) (hT : E.rank t=0) (hNe : r≠t)
    (A : SeedAnchoredRimArm E v r t) : False := by
  let B : SeedAnchoredRimArm E v t t := ⟨[],by simp,by simp,rfl⟩
  exact hNe (List.cons.inj (seed_anchored_rim_arm_unique hV hR hT A B)).1

end
end JSP960.TrueFourCycle

