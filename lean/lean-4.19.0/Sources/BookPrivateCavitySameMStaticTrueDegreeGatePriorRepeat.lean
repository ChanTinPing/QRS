module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalAncestry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGatePriorBirths (X : Finset Offer) (k : ℕ) : Finset Offer :=
  X.filter (fun q=>q.c<k)

theorem degree_gate_prior_parent_mem (X : Finset Offer) (H : DegreeGateAncestral X)
    (q : Offer) (hq : q∈X) :
    degreeGateBirthParent q∈degreeGatePositiveSupport (degreeGatePriorBirths X q.c) := by
  change (q.a,q.b)∈degreeGatePositiveSupport (degreeGatePriorBirths X q.c)
  have hr := H q hq
  rcases mem_insert.mp hr with h|h
  · rw [h]; exact mem_insert_self _ _
  · obtain ⟨u,hu,hS⟩ := mem_biUnion.mp h
    have hTop : q.b=u.c := degree_gate_spoke_top hS
    have hu' : u∈degreeGatePriorBirths X q.c := mem_filter.mpr ⟨hu,hTop ▸ q.bc⟩
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨u,hu',hS⟩)

theorem degree_gate_support_mono (X Y : Finset Offer) (hXY : X⊆Y) :
    degreeGatePositiveSupport X⊆degreeGatePositiveSupport Y := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mem_insert_self _ _
  · obtain ⟨q,hq,he⟩ := mem_biUnion.mp hz
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨q,hXY hq,he⟩)

theorem degree_gate_prior_ancestral (X : Finset Offer) (H : DegreeGateAncestral X) (k : ℕ) :
    DegreeGateAncestral (degreeGatePriorBirths X k) := by
  intro q hq
  have h := mem_filter.mp hq
  apply degree_gate_support_mono (degreeGatePriorBirths X q.c) _
    (fun t ht=>mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans h.2⟩)
  exact degree_gate_prior_parent_mem X H q h.1

theorem degree_gate_prior_vertex_iff (X : Finset Offer) (H : DegreeGateAncestral X) (k : ℕ) (z : ℕ) :
    z∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X k)) ↔
      z=0 ∨ z=1 ∨ (z∈X.image Offer.c ∧ z<k) := by
  rw [degree_gate_ancestral_vertex_roster _ (degree_gate_prior_ancestral X H k)]
  simp only [mem_insert]
  have h : z∈(degreeGatePriorBirths X k).image Offer.c ↔ z∈X.image Offer.c ∧ z<k := by
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    · rintro ⟨h,hl⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hl⟩,rfl⟩
  rw [h]

def degreeGatePaidRepeats (s : DegreeGateCoverChart) (X : Finset Offer) : Finset Offer :=
  X.filter (fun q=>∃ z∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c)),
    s.φ z=s.φ q.c)

theorem degree_gate_paid_repeat_of_ordered_label (s : DegreeGateCoverChart)
    (X : Finset Offer) (H : DegreeGateAncestral X)
    (x y : ℕ) (hx : x∈degreeGateEdgeVertices (degreeGatePositiveSupport X))
    (hy : y∈degreeGateEdgeVertices (degreeGatePositiveSupport X))
    (hxy : x<y) (hEq : s.φ x=s.φ y) (hRoot : s.φ 0≠s.φ 1) :
    ∃ q∈degreeGatePaidRepeats s X, q.c=y := by
  have hz : y∈X.image Offer.c := by
    rw [degree_gate_ancestral_vertex_roster X H] at hy
    rcases mem_insert.mp hy with hy|hy
    · omega
    · rcases mem_insert.mp hy with hy|hy
      · have hx0 : x=0 := by omega
        exact False.elim (hRoot (by rwa [hx0,hy] at hEq))
      · exact hy
  obtain ⟨q,hq,hqc⟩ := mem_image.mp hz
  refine ⟨q,mem_filter.mpr ⟨hq,⟨x,?_,hqc.symm ▸ hEq⟩⟩,hqc⟩
  rw [degree_gate_prior_vertex_iff X H q.c x]
  rw [degree_gate_ancestral_vertex_roster X H] at hx
  rcases mem_insert.mp hx with rfl|hx
  · exact Or.inl rfl
  rcases mem_insert.mp hx with rfl|hx
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨hx,by omega⟩)

theorem degree_gate_min_paid_repeat (s : DegreeGateCoverChart) (X : Finset Offer)
    (H : DegreeGateAncestral X) (hRoot : s.φ 0≠s.φ 1)
    (hNo : ¬Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X))) :
    ∃ q∈X, Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c))) ∧
      ∃ z∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c)),s.φ z=s.φ q.c := by
  have hRne : (degreeGatePaidRepeats s X).Nonempty := by
    have h := hNo
    rw [Set.InjOn] at h
    push_neg at h
    obtain ⟨x,hx,y,hy,hEq,hne⟩ := h
    rcases lt_or_gt_of_ne hne with hLt|hGt
    · obtain ⟨q,hq,_⟩ := degree_gate_paid_repeat_of_ordered_label s X H x y hx hy hLt hEq hRoot
      exact ⟨q,hq⟩
    · obtain ⟨q,hq,_⟩ := degree_gate_paid_repeat_of_ordered_label s X H y x hy hx hGt hEq.symm hRoot
      exact ⟨q,hq⟩
  obtain ⟨q,hq,hMin⟩ := Finset.exists_min_image (degreeGatePaidRepeats s X) Offer.c hRne
  have hp := mem_filter.mp hq
  refine ⟨q,hp.1,?_,hp.2⟩
  intro a ha b hb hEq
  by_contra hne
  have hOrd (x y : ℕ)
      (hx : x∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c)))
      (hy : y∈degreeGateEdgeVertices (degreeGatePositiveSupport (degreeGatePriorBirths X q.c)))
      (hLt : x<y) (hEq : s.φ x=s.φ y) : False := by
    have hx' := (degree_gate_prior_vertex_iff X H _ _).mp hx
    have hy' := (degree_gate_prior_vertex_iff X H _ _).mp hy
    have hEarlier : y<q.c := by
      rcases hy' with h|h|h
      · have ha := q.ab; have hb := q.bc; omega
      · have ha := q.ab; have hb := q.bc; omega
      · exact h.2
    have hx0 : x∈degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
      rw [degree_gate_ancestral_vertex_roster X H]
      rcases hx' with h|h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h)))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h.1)))
    have hy0 : y∈degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
      rw [degree_gate_ancestral_vertex_roster X H]
      rcases hy' with h|h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h)))
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr h.1)))
    obtain ⟨u,hu,huy⟩ := degree_gate_paid_repeat_of_ordered_label s X H x y hx0 hy0 hLt hEq hRoot
    exact (not_lt_of_ge (huy ▸ hMin u hu)) hEarlier
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact hOrd a b ha hb hlt hEq
  · exact hOrd b a hb ha hgt hEq.symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
