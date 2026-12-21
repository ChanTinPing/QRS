module

public import TrueFourCycleEffectiveSignedResourceProxyPathPhysicalSlotsOccupied
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSlotClosure
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedAnchorUnique
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Recover precisely the star centre and the two literal ordered
resources from a distinguished actual slot orientation. This dependent
chart is concurrent across all retained path lengths. -/
theorem effective_proxy_signed_slot_star_exists
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (D : ℝ) (q : T) (i : Fin 3) :
    ∃ u : GraphVertex g,∃ a b : effectivePhysicalSpoke g u,
      a.val=rawProxyPhysicalIncidence g T hw q (ρ q i 0) ∧
      b.val=rawProxyPhysicalIncidence g T hw q (ρ q i 1) ∧
      effectivePhysicalLink g u D a b=D⁻¹ := by
  let r (j : Fin 3) := rawProxyPhysicalIncidence g T hw q (ρ q i j)
  have he (j : Fin 3) : (r j).val∈faceEdges q.val :=
    (nativeOrderedTriangleRoot q.val _).property
  have hNe : (r 0).val≠(r 1).val := by
    intro hh
    exact (by decide : (0:Fin 3)≠1) ((ρ q i).injective
      (raw_proxy_physical_incidence_injective g T hw q (Subtype.ext hh)))
  obtain ⟨u,x,y,hx,hy,hMask,_⟩ :=
    effective_proxy_oriented_face_pair_is_occupied g q.val (hw q.val q.property)
      (r 0) (r 1) (he 0) (he 1) hNe D
  exact ⟨u,x,y,hx,hy,hMask⟩

def effectiveProxySignedSlotStar
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (D : ℝ) (q : T) (i : Fin 3) :
    EffectiveProxyOrientedStarPair g :=
  let Z := effective_proxy_signed_slot_star_exists g T hw ρ D q i
  ⟨Z.choose,Z.choose_spec.choose,Z.choose_spec.choose_spec.choose⟩

theorem effective_proxy_signed_slot_star_spec
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (D : ℝ) (q : T) (i : Fin 3) :
    let z := effectiveProxySignedSlotStar g T hw ρ D q i
    z.2.1.val=rawProxyPhysicalIncidence g T hw q (ρ q i 0) ∧
      z.2.2.val=rawProxyPhysicalIncidence g T hw q (ρ q i 1) ∧
      effectivePhysicalLink g z.1 D z.2.1 z.2.2=D⁻¹ :=
  (effective_proxy_signed_slot_star_exists g T hw ρ D q i).choose_spec.choose_spec.choose_spec

/-- Direct push from actual slots to all occupied ordered pairs. The
upper bound is differentiated by physical role, while the second and
third clock factors may still depend on the actual offered triangle. -/
theorem effective_proxy_signed_chosen_star_slot_majorant
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    {D : ℝ} (hD : 0<D) (hSort : ∀ e∈g.toFinset,e.1<e.2) (passive : Bool)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (hRow : ∀ q i,ρ q i (if passive then 2 else 0)=i)
    (F : ∀ u : GraphVertex g,Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (A : T→Fin 3→ℝ)
    (hA : ∀ q i,let z := effectiveProxySignedSlotStar g T hw ρ D q i
      |A q i|≤|F z.1 z.2.1 z.2.2|) :
    (∑ q : T,∑ i : Fin 3,|A q i|)≤
      ∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun a b=>D*effectivePhysicalLink g u D a b) (F u) := by
  apply effective_proxy_actual_slot_occupied_bound g T hw hD passive ρ hRow F A
  intro q i u a b ha hb _
  let z := effectiveProxySignedSlotStar g T hw ρ D q i
  have hz := effective_proxy_signed_slot_star_spec g T hw ρ D q i
  have he₁ : z.2.1.val=a.val := hz.1.trans ha.symm
  have he₂ : z.2.2.val=b.val := hz.2.1.trans hb.symm
  have hne : a.val.val≠b.val.val := by
    rw [ha,hb]
    intro h
    exact (by decide : (0:Fin 3)≠1) ((ρ q i).injective
      (raw_proxy_physical_incidence_injective g T hw q (Subtype.ext h)))
  have he : (⟨u,a,b⟩ : EffectiveProxyOrientedStarPair g)=z :=
    effective_proxy_oriented_star_pair_key_unique g hSort _ _ hne he₁.symm he₂.symm
  have HH := hA q i
  change |A q i|≤|F z.1 z.2.1 z.2.2| at HH
  rw [←he] at HH
  exact HH

#print axioms effective_proxy_signed_slot_star_exists
#print axioms effective_proxy_signed_slot_star_spec
#print axioms effective_proxy_signed_chosen_star_slot_majorant
end
end JSP960.TrueFourCycle
