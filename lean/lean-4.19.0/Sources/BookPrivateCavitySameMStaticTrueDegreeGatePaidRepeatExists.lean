module

public import BookPrivateCavitySameMStaticTrueDegreeGateAncestralSupport
public import BookPrivateCavitySameMStaticTrueDegreeGateRepeatCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_first_repeat_in_order {X Y : Type*} (φ : X→Y) (A : List X)
    (hA : ¬(A.map φ).Nodup) :
    ∃ B x C,A=B++x::C ∧ (B.map φ).Nodup ∧ φ x∈B.map φ := by
  induction A using List.reverseRecOn with
  | nil => simp at hA
  | append_singleton U t ih =>
    by_cases hU : (U.map φ).Nodup
    · have hM : φ t∈U.map φ := by
        by_contra hm
        apply hA
        rw [List.map_append,List.map_singleton,List.nodup_append]
        exact ⟨hU,by simp,fun a ha b ht hab=>hm ((hab.trans (List.mem_singleton.mp ht)) ▸ ha)⟩
      exact ⟨U,t,[],rfl,hU,hM⟩
    · obtain ⟨B,x,C,hBC,hB,hx⟩ := ih hU
      exact ⟨B,x,C++[t],by simp [hBC,List.append_assoc],hB,hx⟩

theorem degree_gate_equal_physical_two_foci_force_collision (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (X : Finset Offer) (hX : X⊆s.roster)
    (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster)
    (hne : t≠u) (hT : s.physical t=s.physical u) (f g : Edge)
    (hf : f∈t.edges) (hg : g∈u.edges)
    (hfX : f∈degreeGatePositiveSupport X) (hgX : g∈degreeGatePositiveSupport X)
    (hEq : degreeGatePaintEdge s.φ f=degreeGatePaintEdge s.φ g) :
    ¬Set.InjOn s.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) := by
  intro hInj
  have hSub := degree_gate_positive_support_sub s hs X hX
  have hOrd (r : Edge) (hr : r∈degreeGatePositiveSupport X) :=
    (s.ord r (List.mem_toFinset.mp (hSub hr))).1
  have h := degree_gate_paint_injective_on_edges _ s.φ hInj hOrd hfX hgX hEq
  exact hne (s.localUnique t ht u hu hT ⟨f,hf,h.symm ▸ hg⟩)

theorem degree_gate_ancestral_vertex_roster (X : Finset Offer) (H : DegreeGateAncestral X) :
    degreeGateEdgeVertices (degreeGatePositiveSupport X)=insert 0 (insert 1 (X.image Offer.c)) := by
  ext x
  rw [degree_gate_positive_support_vertices_mem]
  simp only [mem_insert]
  constructor
  · rintro (h|h|⟨q,hq,hA|hB|hC⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact hA.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).1
    · exact hB.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).2
    · exact Or.inr (Or.inr (mem_image.mpr ⟨q,hq,hC.symm⟩))
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨q,hq,hqv⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨q,hq,Or.inr (Or.inr hqv.symm)⟩)

theorem degree_gate_first_repeat_after_prefix {X Y : Type*} (φ : X→Y)
    (R : List Y) (A : List X) (hR : R.Nodup) (hA : ¬(R++A.map φ).Nodup) :
    ∃ B x C,A=B++x::C ∧ (R++B.map φ).Nodup ∧ φ x∈R++B.map φ := by
  induction A using List.reverseRecOn with
  | nil => exact False.elim (hA (by simpa using hR))
  | append_singleton U t ih =>
    by_cases hU : (R++U.map φ).Nodup
    · have hM : φ t∈R++U.map φ := by
        by_contra hm
        apply hA
        rw [List.map_append,List.map_singleton,←List.append_assoc,List.nodup_append]
        exact ⟨hU,by simp,fun a ha b ht hab=>hm ((hab.trans (List.mem_singleton.mp ht)) ▸ ha)⟩
      exact ⟨U,t,[],rfl,hU,hM⟩
    · obtain ⟨B,x,C,hBC,hB,hx⟩ := ih hU
      exact ⟨B,x,C++[t],by simp [hBC,List.append_assoc],hB,hx⟩

/-- For coincident physical marked foci the first repeat is genuinely
within the ancestor-closed positive births, not in an artificial
extension after the witness. The root labels are assumed distinct. -/
theorem degree_gate_first_paid_repeat_exists (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (X : Finset Offer) (hX : X⊆s.roster) (H : DegreeGateAncestral X)
    (A : List Offer) (hA : A.toFinset=X) (hRoot : s.φ 0≠s.φ 1)
    (t u : Offer) (ht : t∈s.roster) (hu : u∈s.roster)
    (hne : t≠u) (hT : s.physical t=s.physical u) (f g : Edge)
    (hf : f∈t.edges) (hg : g∈u.edges)
    (hfX : f∈degreeGatePositiveSupport X) (hgX : g∈degreeGatePositiveSupport X)
    (hEq : degreeGatePaintEdge s.φ f=degreeGatePaintEdge s.φ g) :
    ∃ U q V, A=U++q::V ∧
      (s.φ 0::s.φ 1::U.map (s.φ∘Offer.c)).Nodup ∧
      s.φ q.c∈(s.φ 0::s.φ 1::U.map (s.φ∘Offer.c)) := by
  have hNo := degree_gate_equal_physical_two_foci_force_collision s hs X hX t u ht hu hne hT f g hf hg hfX hgX hEq
  let W := 0::1::A.map Offer.c
  have hW : W.toFinset=degreeGateEdgeVertices (degreeGatePositiveSupport X) := by
    rw [degree_gate_ancestral_vertex_roster X H]
    ext q
    simp only [W,List.toFinset_cons,List.mem_toFinset,List.mem_map,mem_insert,mem_image]
    simp [←hA]
  have hNot : ¬(W.map s.φ).Nodup := by
    intro h
    apply hNo
    rw [←hW]
    intro x hx y hy hEq
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map s.φ h)).mp h x
      (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) hEq
  have hNot' : ¬([s.φ 0,s.φ 1]++A.map (s.φ∘Offer.c)).Nodup := by
    simpa only [W,List.map_cons,List.map_map,List.cons_append,List.nil_append] using hNot
  exact degree_gate_first_repeat_after_prefix (s.φ∘Offer.c) [s.φ 0,s.φ 1] A
    (by simp [hRoot]) hNot'
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
