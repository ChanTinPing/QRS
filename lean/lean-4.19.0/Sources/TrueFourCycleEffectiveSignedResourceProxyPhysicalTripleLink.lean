module

public import TrueFourCycleEffectiveSignedResourceProxyTripleCommon
public import TrueFourCycleEffectiveShortOccupiedPathChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Unit support of the actual normalized star link. -/
def effectiveProxyLinkSupport (g : Graph) (u : GraphVertex g)
    (e f : effectivePhysicalSpoke g u) : Prop :=
  offEndpoint u.1 e.1.1≠offEndpoint u.1 f.1.1 ∧
    edge (offEndpoint u.1 e.1.1) (offEndpoint u.1 f.1.1)∈g.toFinset

set_option maxHeartbeats 4300000 in
theorem effective_proxy_actual_link_square_offdiag (n r : ℕ) (g : Graph)
    (u : GraphVertex g) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hV : ∀ e∈g.toFinset,e.2<n) (hNo : ¬degreeGateTripleLarge n r g)
    {D : ℝ} (e f : effectivePhysicalSpoke g u) (hef : e≠f) :
    (effectivePhysicalLink g u D*effectivePhysicalLink g u D) e f ≤ (r:ℝ)/D^2 := by
  let S : Finset (effectivePhysicalSpoke g u) := univ.filter fun x=>
    effectiveProxyLinkSupport g u e x ∧ effectiveProxyLinkSupport g u x f
  let rim := effectivePhysicalRimOf n g u hSort hV
  let a : Fin n := ⟨u.val,effective_physical_graph_vertex_bound n g u hSort hV⟩
  let b := rim e
  let c := rim f
  have hb : b≠a := fun h=>
    (star_edge_offEndpoint u.1 e.1.1 (hSort _ e.1.2) e.2).2 (congrArg Fin.val h)
  have hc : c≠a := fun h=>
    (star_edge_offEndpoint u.1 f.1.1 (hSort _ f.1.2) f.2).2 (congrArg Fin.val h)
  have hbc : b≠c := fun h=>hef (rim.injective h)
  have hh := effective_proxy_no_triple_large_tips n r g a b c (Ne.symm hb) (Ne.symm hc) hbc hNo
  have hSub : S.map rim⊆effectiveProxyTripleTips n g a b c := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hx₁,hx₂⟩ := (Finset.mem_filter.mp hx).2
    have hxA := star_edge_offEndpoint u.1 x.1.1 (hSort _ x.1.2) x.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,?_,?_,?_⟩
    · intro hs
      exact hxA.2 (congrArg Fin.val hs)
    · intro hs
      exact hx₁.1 (congrArg Fin.val hs.symm)
    · intro hs
      exact hx₂.1 (congrArg Fin.val hs)
    · change canonicalEdge u.1 (offEndpoint u.1 x.1.1)∈g
      change edge u.1 (offEndpoint u.1 x.1.1)∈g
      rw [hxA.1]
      exact List.mem_toFinset.mp x.1.2
    · exact List.mem_toFinset.mp hx₁.2
    · change edge (offEndpoint u.1 f.1.1) (offEndpoint u.1 x.1.1) ∈ g
      rw [edge_comm]
      exact List.mem_toFinset.mp hx₂.2
  have hcard : S.card≤r := by
    have H := Finset.card_le_card hSub
    rw [Finset.card_map] at H
    exact H.trans hh.le
  have hEq : (effectivePhysicalLink g u D*effectivePhysicalLink g u D) e f =
      (S.card:ℝ)*(D⁻¹)^2 := by
    rw [Matrix.mul_apply]
    have H (x : effectivePhysicalSpoke g u) :
        effectivePhysicalLink g u D e x*effectivePhysicalLink g u D x f=
          if effectiveProxyLinkSupport g u e x ∧ effectiveProxyLinkSupport g u x f then (D⁻¹)^2 else 0 := by
      unfold effectivePhysicalLink effectiveProxyLinkSupport
      split_ifs <;> first | tauto | ring
    simp_rw [H]
    rw [←sum_filter]
    change (∑ x∈S,(D⁻¹)^2) = _
    simp only [sum_const,nsmul_eq_mul]
  rw [hEq,inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity : 0≤D^2)

#print axioms effective_proxy_actual_link_square_offdiag
end
end JSP960.TrueFourCycle
