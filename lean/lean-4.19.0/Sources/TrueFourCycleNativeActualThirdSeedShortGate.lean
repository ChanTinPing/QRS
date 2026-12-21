module

public import TrueFourCycleNativeActualOrdinaryArmInduced
public import TrueFourCycleTetrahedralCore
@[expose] public section

/-! If the arm of a third-seed contact consists of one birth,
the other initial parent also supplies a physical exceptional face.
The extra itself is not an older parent slot of that birth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

private theorem sorted_face_exists {x y z : ℕ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ U : Offer, faceVerts U = {x,y,z} := by
  classical
  rcases lt_or_gt_of_ne hxy with hxy|hyx <;>
    rcases lt_or_gt_of_ne hxz with hxz|hzx <;>
    rcases lt_or_gt_of_ne hyz with hyz|hzy
  · exact ⟨⟨x,y,z,hxy,hyz⟩,rfl⟩
  · exact ⟨⟨x,z,y,hxz,hzy⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨z,x,y,hzx,hxy⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨y,x,z,hyx,hxz⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · omega
  · exact ⟨⟨y,z,x,hyz,hzx⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩
  · exact ⟨⟨z,y,x,hzy,hyx⟩,by ext a; simp [or_comm,or_left_comm,or_assoc]⟩

private theorem seed_edge_not_from_positive_rank {E : Enrollment} {x y : ℕ}
    (hx : 0<E.rank x) : edge x y∉E.seed := by
  intro h
  have hs := E.seedInitial _ h
  rcases le_total x y with hxy|hyx
  · rw [edge_of_le hxy] at hs
    exact (Nat.ne_of_gt hx) hs.1
  · rw [edge_comm,edge_of_le hyx] at hs
    exact (Nat.ne_of_gt hx) hs.2

theorem short_third_seed_arm_has_alternate_exceptional_face
    {E : Enrollment} (offers : Finset Offer) {T U : Offer} {v a x y : ℕ}
    (hSeed : E.seed=faceEdges T) (hT : faceVerts T={v,a,y})
    (hv : E.rank v=0) (ha : E.rank a=0) (hy : E.rank y=0)
    (hvy : v≠y) (hay : a≠y) (hxy : x≠y)
    (hLink : ascendingAnchorLink E v a x)
    (hU : faceVerts U={x,y,v})
    (hOffer : ∀ V : Offer,faceEdges V⊆insert (edge x y) E.ordinary → V≠T → V∈offers) :
    ∃ V∈oneExtraFaces E offers (edge x y), V≠U ∧ faceVerts V={x,y,a} := by
  classical
  have hax : a≠x := hLink.1.2.2.1
  have hVA : a≠v := hLink.1.1
  have hx : 0<E.rank x := by have h := hLink.2; omega
  obtain ⟨V,hV⟩ := sorted_face_exists hxy hax.symm hay.symm
  have hmem (z : ℕ) (hz : z=x∨z=y∨z=a) : z∈faceVerts V := by
    rw [hV]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hz
  have hvx := hmem x (Or.inl rfl)
  have hvy' := hmem y (Or.inr (Or.inl rfl))
  have hva := hmem a (Or.inr (Or.inr rfl))
  have hEF := faceEdges_eq_of_three hvx hvy' hva hxy hax.symm hay.symm
  have hAX : edge x a∈E.ordinary := by
    rw [edge_comm]
    exact hLink.1.2.2.2.2.2.1
  have hYA : edge y a∈E.seed := by
    rw [hSeed]
    exact edge_mem_faceEdges_iff.mpr ⟨by rw [hT]; simp,by rw [hT]; simp,hay.symm⟩
  have hOrd : faceEdges V⊆insert (edge x y) E.ordinary := by
    rw [hEF]
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem hAX
    · exact Finset.mem_insert_of_mem (E.seedOrdinary hYA)
  have hVT : V≠T := by
    intro h
    exact seed_edge_not_from_positive_rank hx
      (hSeed.symm ▸ (h ▸ edge_mem_faceEdges_iff.mpr ⟨hvx,hvy',hxy⟩))
  have hVU : V≠U := by
    intro h
    have hA : a∈faceVerts U := h ▸ hva
    rw [hU] at hA
    simp [hax,hay,hVA] at hA
  have hEnable : enabled E.seed V=true := by
    have hBound : faceEdges V∩E.seed⊆{edge y a} := by
      rw [hEF]
      intro e he
      obtain ⟨hE,hS⟩ := Finset.mem_inter.mp he
      simp only [Finset.mem_insert,Finset.mem_singleton] at hE
      rcases hE with rfl|rfl|rfl
      · exact (seed_edge_not_from_positive_rank hx hS).elim
      · exact (seed_edge_not_from_positive_rank hx hS).elim
      · exact Finset.mem_singleton_self _
    have hCard := Finset.card_le_card hBound
    rw [Finset.card_singleton] at hCard
    exact decide_eq_true (by omega : (faceEdges V∩E.seed).card<2)
  have hNoBirth : ¬E.birthFace V := by
    rintro ⟨a',ha',hr,hF⟩
    rw [hV] at ha'
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha'
    rcases ha' with rfl|rfl|rfl
    · have hyIns : y∈insert a' (E.parents a') := hF ▸ hvy'
      simp [hxy.symm,ordinary_anchor_link_is_two_actual_backslots hv hLink,hvy.symm,hay.symm] at hyIns
    · omega
    · omega
  have hF : V∈oneExtraFaces E offers (edge x y) := by
    refine Finset.mem_filter.mpr ⟨hOffer V hOrd hVT,edge_mem_faceEdges_iff.mpr ⟨hvx,hvy',hxy⟩,?_,hEnable,hNoBirth⟩
    intro e he
    obtain ⟨hef,hn⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_insert.mp (hOrd hef)).resolve_left (fun h=>hn (Finset.mem_singleton.mpr h))
  exact ⟨V,hF,hVU,hV⟩

end
end JSP960.TrueFourCycle

