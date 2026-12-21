module

public import CriticalQueryTrueResidualForestActualEditReferenceMass
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype X] [DecidableEq X]

noncomputable instance forestPhysicalRetainedFintype
    (R : Finset X) (G : SimpleGraph X) (keep : SimpleGraph V→Prop) :
    Fintype (ForestPhysicalRetained R G keep) := by
  unfold ForestPhysicalRetained
  exact Fintype.ofFinite _

def forestPhysicalExterior
    (a b : E→V) (R : Finset X) (G : SimpleGraph X) (keep : SimpleGraph V→Prop)
    (x y : FeasibleEdgeState E (forestGraphicFeasible a b))
    (w : ForestPhysicalRetained R G keep) : V→Option X :=
  forestEditExterior a b x.val y.val w.val

def forestPhysicalEditHole
    (a b : E→V) (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (S T : Finset E) (w : V→X) : Finset X :=
  residualClosedHole G R ((univ : Finset (ForestEditOutside a b S T)).image (w ∘ Subtype.val))

/-- The true one-edge comparison, with the common exterior and both true
ordered shapes constructed internally. Only estimates of the two local
induced embedding counts in that physical hole remain as inputs. -/
theorem forest_true_one_edit_clip
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i))) (hNe : ∀ i,a i≠b i)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (keep : SimpleGraph V→Prop)
    (F : ForestPhysicalRetained R G keep→FeasibleEdgeState E (forestGraphicFeasible a b))
    (hDecode : ∀ w x,F w=x ↔ G.comap w.val=forestGraphicGraph a b x.val)
    (hKeep : ∀ x : FeasibleEdgeState E (forestGraphicFeasible a b),keep (forestGraphicGraph a b x.val))
    (P : FiniteLaw (ForestPhysicalRetained R G keep)) (w : ForestPhysicalRetained R G keep)
    (y : FeasibleEdgeState E (forestGraphicFeasible a b)) (c : ℝ) (hc : 0<c) (hUniform : ∀ w,P.mass w=c)
    (hPos : 0<edgeHeatBathRate p (F w).val y.val) (D pHost eH eC : ℝ)
    (hD : 0<D) (hpHost : pHost<1)
    (H := forestPhysicalEditHole a b R G (F w).val y.val w.val)
    (hH : H=forestPhysicalEditHole a b R G (F w).val y.val w.val)
    (hN : 0<(H.card:ℝ))
    (hBudget : ∀ W : Finset E, W=(F w).val ∨ W=y.val →
      ∀ (t : ForestShape) (f : ForestPosition t ≃ ForestEditInside a b (F w).val y.val),
      (∀ i j,forestPosAdj t i j ↔ (forestGraphicGraph a b W).Adj (f i).val (f j).val) →
      0<((forestLabelings H G t none).card:ℝ) ∧
      |Real.log (((forestLabelings H G t none).card:ℝ)/forestWholeScale (H.card:ℝ) D t)|≤eH*(t.mass:ℝ) ∧
      eC*(t.mass:ℝ)≤1/2 ∧
      |forestInducedCount H G t none ∅/((forestLabelings H G t none).card:ℝ)/
        (1-pHost)^(forestChordPairs t).card-1|≤eC*(t.mass:ℝ)) :
    let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
    let ext := forestPhysicalExterior a b R G keep
    forestExteriorClippedLog P F ext q (F w) y (ext (F w) y w) ≤
      (|Real.log ((D/(H.card:ℝ))/(1-pHost)/(p/(1-p)))|+
       (2*eH+4*eC)*forestActualEditFootprint a b p (F w).val y.val)^2 := by
  classical
  let x := F w
  change 0<edgeHeatBathRate p x.val y.val at hPos
  have hNear : edgeBirthNeighbor x.val y.val ∨ edgeBirthNeighbor y.val x.val := by
    unfold edgeHeatBathRate at hPos
    split_ifs at hPos with h₁ h₂
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact (lt_irrefl _ hPos).elim
  obtain ⟨t₁,t₂,f₁,f₂,hA₁,hA₂,hB,hNo₁,hNo₂,htm⟩:=forest_edit_two_charts a b x.val y.val x.property y.property hNear hNe
  let G₁ := forestGraphicGraph a b x.val
  let G₂ := forestGraphicGraph a b y.val
  let K := ForestEditOutside a b x.val y.val
  let E₁ := forestEditAllLabels a b x.val y.val t₁ f₁
  let E₂ := forestEditAllLabels a b x.val y.val t₂ f₂
  let B := forestEditExteriorGraph a b x.val y.val
  let e : K→X := w.val ∘ Subtype.val
  have he : ForestExactAssign R G B e := by
    refine ⟨fun j=>w.property.1 j.val,w.property.2.1.comp Subtype.val_injective,?_⟩
    intro i j
    have h := (hDecode w x).mp rfl
    exact Iff.of_eq (congrArg (fun A : SimpleGraph V=>A.Adj i.val j.val) h)
  let ext := forestPhysicalExterior a b R G keep
  let z := ext x y w
  have hext (u : ForestPhysicalRetained R G keep) : ext y x u=ext x y u :=
    forest_edit_exterior_symmetric a b y.val x.val u.val
  have eA₁ := forest_physical_exterior_fiber_chart R G keep F (fun a'=>forestGraphicGraph a b a'.val)
    hDecode x (hKeep x) a b x.val y.val w.val t₁ E₁ (forest_edit_chart_exact_outside a b x.val y.val t₁ f₁)
  have eA₂ := forest_physical_exterior_fiber_chart R G keep F (fun a'=>forestGraphicGraph a b a'.val)
    hDecode y (hKeep y) a b x.val y.val w.val t₂ E₂ (forest_edit_chart_exact_outside a b x.val y.val t₂ f₂)
  have ee :
      { u : ForestPhysicalRetained R G keep // F u=y ∧ ext y x u=z } ≃
      { f : ForestPosition t₂⊕K→X // ForestExactAssign R G (G₂.comap E₂) f ∧
          ∀ j,f (.inr j)=e j } :=
    (Equiv.subtypeEquivRight (fun u=>by rw [hext u]; rfl)).trans eA₂
  obtain ⟨hEx,hEy,hedge⟩:=forest_edit_chart_edge_counts a b hI hNe x.val y.val hNear t₁ t₂ f₁ f₂ hA₁ hA₂
  let k := Nat.card B.edgeSet
  let o := p/(1-p)
  let C := o^k/edgeLawNorm (forestGraphicFeasible a b) o
  let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
  obtain ⟨hC,hqx,hqy⟩:=forest_reference_mass_common_const a b p hp hp1 x y k t₁.edges t₂.edges hEx hEy
  obtain ⟨hL₁,hHom₁,hEC₁,hChord₁⟩:=hBudget x.val (Or.inl rfl) t₁ f₁ (fun i j=>(hA₁ i j).symm)
  obtain ⟨hL₂,hHom₂,hEC₂,hChord₂⟩:=hBudget y.val (Or.inr rfl) t₂ f₂ (fun i j=>(hA₂ i j).symm)
  have hlocal := forest_common_physical_exterior_clip P F ext q x y z c C o pHost D hc hC
    (div_pos hp (sub_pos.mpr hp1)) hUniform R G B e he t₁ t₂ (G₁.comap E₁) (G₂.comap E₂)
    hA₁ hA₂ (fun _ _=>Iff.rfl) (fun i j=>(hB i j).symm) hNo₁ hNo₂ hqx hqy eA₁ ee hedge
    (eH*t₁.mass) (eH*t₂.mass) (eC*t₁.mass) (eC*t₂.mass) hD hpHost htm.symm
    H hH hN hL₁ hL₂ hHom₁ hHom₂ hEC₁ hEC₂ hChord₁ hChord₂
  have hm : t₁.mass=(forestEditRegion a b x.val y.val).card := by
    rw [←forest_position_card t₁]
    exact (Fintype.card_congr f₁).trans (Fintype.card_coe _)
  have hfoot := forest_edit_footprint_region_card a b hNe p x.val y.val hPos
  refine hlocal.trans_eq ?_
  rw [←htm,hm,←hfoot]
  dsimp only [x,o]
  ring

end
end JSP960.CriticalQuery.Predictable

