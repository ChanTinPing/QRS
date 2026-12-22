module

public import TrueFourCycleEffectiveSignedResourceProxyPathOrientedIncidenceSum
public import TrueFourCycleRawProxyPhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Exact actual triangle-role carrier used by the raw proxy field.
For each fixed opposite-root selection the ordered primal pair is
injective; a passive role indexes the row by the third edge. -/
theorem effective_proxy_actual_slot_occupied_bound
    (g : Graph) (T : Finset Offer) (hT : ∀ j∈T,Eligible g j)
    {D : ℝ} (hD : 0<D) (passive : Bool)
    (ρ : T→Fin 3→Fin 3≃Fin 3)
    (hRow : ∀ q i,ρ q i (if passive then 2 else 0)=i)
    (F : ∀ u : GraphVertex g,Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (z : T→Fin 3→ℝ)
    (hComp : ∀ q i (u : GraphVertex g) (a b : effectivePhysicalSpoke g u),
      a.val=rawProxyPhysicalIncidence g T hT q (ρ q i 0) →
      b.val=rawProxyPhysicalIncidence g T hT q (ρ q i 1) →
      effectivePhysicalLink g u D a b=D⁻¹→|z q i|≤|F u a b|) :
    (∑ q : T,∑ i : Fin 3,|z q i|) ≤
      ∑ u : GraphVertex g,effectiveOccupiedAbs
        (fun a b=>D*effectivePhysicalLink g u D a b) (F u) := by
  classical
  let X := T×Fin 3
  let r (x : X) (j : Fin 3) := rawProxyPhysicalIncidence g T hT x.1 (ρ x.1 x.2 j)
  let w (x : X) := rawProxyPhysicalIncidence g T hT x.1 x.2
  have hMem (x : X) (j : Fin 3) : (r x j).val∈faceEdges x.1.val :=
    (nativeOrderedTriangleRoot x.1.val _).property
  have hNe (x : X) (j k : Fin 3) (h : j≠k) : (r x j).val≠(r x k).val := by
    intro he
    apply h
    exact (ρ x.1 x.2).injective
      (raw_proxy_physical_incidence_injective g T hT x.1 (Subtype.ext he))
  have hDist : ∀ x,(w x).val=(if passive then (r x 2).val else (r x 0).val) := by
    intro x
    cases passive <;>
      simpa only [Bool.false_eq_true,ite_false,ite_true,r,w] using
        congrArg (fun j=> (rawProxyPhysicalIncidence g T hT x.1 j).val)
          (hRow x.1 x.2).symm
  have hInj : Function.Injective (fun x : X=>(x.1.val,(w x).val)) := by
    rintro ⟨q,i⟩ ⟨q',i'⟩ h
    have hq : q=q' := Subtype.ext (congrArg Prod.fst h)
    subst q'
    have hi : i=i' := raw_proxy_physical_incidence_injective g T hT q
      (Subtype.ext (congrArg Prod.snd h))
    subst i'
    rfl
  have hSum : (∑ x : X, |z x.1 x.2|) = ∑ q : T, ∑ i : Fin 3, |z q i| :=
    Fintype.sum_prod_type (fun x : X => |z x.1 x.2|)
  rw [←hSum]
  exact effective_proxy_oriented_incidence_fold g hD (fun x : X=>x.1.val)
    (fun x=>r x 0) (fun x=>r x 1) (fun x=>(r x 2).val) (fun x=>(w x).val) passive
    (fun x=>hT _ x.1.property) (fun x=>hMem x 0) (fun x=>hMem x 1)
    (fun x=>hNe x 0 1 (by decide)) (fun x=>hMem x 2)
    (fun x=>⟨hNe x 2 0 (by decide),hNe x 2 1 (by decide)⟩)
    hDist hInj F (fun x=>z x.1 x.2) (fun x u a b=>hComp x.1 x.2 u a b)

#print axioms effective_proxy_actual_slot_occupied_bound
end
end JSP960.TrueFourCycle
