module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSlotStarChart
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveFiberRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralFiberRebase
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActualSlotRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

def effectiveProxySignedChosenCommon
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (D : ℝ) (k : ℕ) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (passive : Bool)
    (law : CutEdge g→Measure ℝ) (t s : ℝ) (q : T) (i : Fin 3) : ℝ :=
  let z := effectiveProxySignedSlotStar g T hw ρ D q i
  let u := z.1
  let x := z.2.1
  let y := z.2.2
  let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
  let m := fun e=>offLifetimeTail (law e)
  let C := if passive then 1 else m (rawProxyPhysicalIncidence g T hw q (ρ q i 2)) s
  C*(∑ w : P,effectiveProxyPathCovariance (fun _ : Fin (k+2)=>clockMeasure)
    (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t s)

/-- Expose the same chosen chart at any representative of the two
ordered physical spokes. The common field can subsequently be folded
over every retained length without making a new choice of anchor. -/
theorem effective_proxy_signed_chosen_common_entry
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (D : ℝ) (k : ℕ) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (ρ : T→Fin 3→Fin 3≃Fin 3) (passive : Bool)
    (law : CutEdge g→Measure ℝ) (t s : ℝ) (q : T) (i : Fin 3)
    (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
    (hx : x.val=rawProxyPhysicalIncidence g T hw q (ρ q i 0))
    (hy : y.val=rawProxyPhysicalIncidence g T hw q (ρ q i 1)) :
    let P := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
    let m := fun e=>offLifetimeTail (law e)
    let C := if passive then 1 else effectiveProxyRimField g u m y x s
    effectiveProxySignedChosenCommon g T hw D k hSort ρ passive law t s q i =
      C*(∑ w : P,effectiveProxyPathCovariance (fun _ : Fin (k+2)=>clockMeasure)
        (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t s) := by
  classical
  intro P m C
  let z := effectiveProxySignedSlotStar g T hw ρ D q i
  have hz := effective_proxy_signed_slot_star_spec g T hw ρ D q i
  let r (j : Fin 3) := rawProxyPhysicalIncidence g T hw q (ρ q i j)
  have hr : Function.Injective r := (raw_proxy_physical_incidence_injective g T hw q).comp (ρ q i).injective
  have hNe : x.val.val≠y.val.val := by
    rw [hx,hy]
    intro h
    exact (by decide : (0:Fin 3)≠1) (hr (Subtype.ext h))
  have hZ : (⟨u,x,y⟩ : EffectiveProxyOrientedStarPair g)=z :=
    effective_proxy_oriented_star_pair_key_unique g hSort _ _ hNe
      (hx.trans hz.1.symm) (hy.trans hz.2.1.symm)
  have hCl := effective_proxy_signed_slot_closure_rim hSort q.val r hr
    (fun j=>(nativeOrderedTriangleRoot q.val (ρ q i j)).property) u x y hx hy m s
  unfold effectiveProxySignedChosenCommon
  dsimp only
  change (if passive then 1 else m (r 2) s)*
      (∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k z.1 z.2.1 z.2.2 hSort,
        effectiveProxyPathCovariance (fun _ : Fin (k+2)=>clockMeasure)
          (effectiveLabelPathLifetimes w.val (fun e=>law e.val)
          (effectiveProxyFullRimLaw g z.1 law)) t s)=_
  rw [←hZ]
  simp only [C,P,hCl]

#print axioms effective_proxy_signed_chosen_common_entry
end
end JSP960.TrueFourCycle
