module

public import CriticalQueryTrueResidualForestActualEditClip
public import CriticalQueryTrueResidualForestActualHoleOdds
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype X] [DecidableEq X]

def forestLocalShapeBudget (H : Finset X) (G : SimpleGraph X) (L : SimpleGraph V)
    (U : Finset V) (D p eH eC : ℝ) : Prop :=
    ∀ (t : ForestShape) (f : ForestPosition t ≃ ↥U),
      (∀ i j,forestPosAdj t i j ↔ L.Adj (f i).val (f j).val) →
      0<((forestLabelings H G t none).card:ℝ) ∧
      |Real.log (((forestLabelings H G t none).card:ℝ)/forestWholeScale (H.card:ℝ) D t)|≤eH*(t.mass:ℝ) ∧
      eC*(t.mass:ℝ)≤1/2 ∧
      |forestInducedCount H G t none ∅/((forestLabelings H G t none).card:ℝ)/
        (1-p)^(forestChordPairs t).card-1|≤eC*(t.mass:ℝ)

/-- End-to-end finite forest remainder comparison after exact common
exterior conditioning. The graph-local numeric bounds and bad mass
must hold for the actual retained labeling, not for an independent hole. -/
theorem forest_physical_remainder_eventTV
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i))) (hNe : ∀ i,a i≠b i)
    (p : ℝ) (hp : 0<p) (hp4 : p≤1/4) (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (keep : SimpleGraph V→Prop)
    (F : ForestPhysicalRetained R G keep→FeasibleEdgeState E (forestGraphicFeasible a b))
    (hDecode : ∀ w x,F w=x ↔ G.comap w.val=forestGraphicGraph a b x.val)
    (hKeep : ∀ x : FeasibleEdgeState E (forestGraphicFeasible a b),keep (forestGraphicGraph a b x.val))
    (P : FiniteLaw (ForestPhysicalRetained R G keep)) (c : ℝ) (hc : 0<c) (hUniform : ∀ w,P.mass w=c)
    (m : ℕ) (hm : ∀ w,(F w).val.card≤m)
    (good : ForestPhysicalRetained R G keep→FeasibleEdgeState E (forestGraphicFeasible a b)→Prop)
    [DecidableRel good]
    (D : ForestPhysicalRetained R G keep→FeasibleEdgeState E (forestGraphicFeasible a b)→ℝ)
    (δ : ForestPhysicalRetained R G keep→ℝ) (eH eC : ℝ) (heH : 0≤eH) (heC : 0≤eC)
    (hδ : ∀ w,0≤δ w) (hδ2 : ∀ w,δ w≤1/2)
    (hBudget : ∀ w y,0<edgeHeatBathRate p (F w).val y.val → good w y →
      let H := forestPhysicalEditHole a b R G (F w).val y.val w.val
      let U := forestEditRegion a b (F w).val y.val
      let q := D w y/(H.card:ℝ)
      0<H.card ∧ 0<D w y ∧ |q-p|≤p*δ w ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b (F w).val) U (D w y) q eH eC ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b y.val) U (D w y) q eH eC) :
    let hp1 : p<1 := lt_of_le_of_lt hp4 (by norm_num)
    let L := 2*eH+4*eC
    EventTVBound (mapLaw P F).mass
      (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1).mass
      (√((4/(1-p))*(2*(p*(Fintype.card E:ℝ)+(1-p)*m)*mean P (fun w=>(4*δ w)^2)+
        4*L^2*(p*(Fintype.card V:ℝ)+1-p)*mean P (fun w=>forestActualCubicMass a b (F w).val)+
        mean P (fun w=>∑ y,edgeHeatBathRate p (F w).val y.val*(if good w y then 0 else 1))))) := by
  classical
  let hp1 : p<1 := lt_of_le_of_lt hp4 (by norm_num)
  let good' := fun w (y : FeasibleEdgeState E (forestGraphicFeasible a b))=>
    0<edgeHeatBathRate p (F w).val y.val ∧ good w y
  have hLog (w : ForestPhysicalRetained R G keep) (y : FeasibleEdgeState E (forestGraphicFeasible a b))
      (hg : good' w y) :=
    hBudget w y hg.1 hg.2
  have hLoc (w : ForestPhysicalRetained R G keep) (y : FeasibleEdgeState E (forestGraphicFeasible a b))
      (hg : good' w y) :
      let ext := forestPhysicalExterior a b R G keep
      let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1
      forestExteriorClippedLog P F ext q (F w) y (ext (F w) y w) ≤
        (4*δ w+(2*eH+4*eC)*forestActualEditFootprint a b p (F w).val y.val)^2 := by
    let H := forestPhysicalEditHole a b R G (F w).val y.val w.val
    let u := D w y/(H.card:ℝ)
    obtain ⟨hH,hD,hq,h₁,h₂⟩:=hLog w y hg
    obtain ⟨_,hu,ho⟩:=forest_physical_hole_odds_error p u (δ w) hp hp4 (hδ w) (hδ2 w) hq
    have hB := forest_true_one_edit_clip a b hI hNe p hp hp1 R G keep F hDecode hKeep
      P w y c hc hUniform hg.1 (D w y) u eH eC hD hu H rfl (by exact_mod_cast hH)
      (fun W hW=>by rcases hW with rfl|rfl; exact h₁; exact h₂)
    refine hB.trans ?_
    have hN : 0≤forestActualEditFootprint a b p (F w).val y.val := by
      rw [forest_edit_footprint_region_card a b hNe p _ _ hg.1]
      positivity
    apply pow_le_pow_left₀ _
      (add_le_add_right ho ((2*eH+4*eC)*forestActualEditFootprint a b p (F w).val y.val))
    exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hN)
  have ht := forest_graphic_actual_footprint_eventTV a b hI hNe p hp hp1 P F
    (forestPhysicalExterior a b R G keep) m hm good' (fun w=>4*δ w) (2*eH+4*eC) hLoc
  have hBad (w : ForestPhysicalRetained R G keep) (y : FeasibleEdgeState E (forestGraphicFeasible a b)) :
      edgeHeatBathRate p (F w).val y.val*(if good' w y then (0:ℝ) else 1)=
      edgeHeatBathRate p (F w).val y.val*(if good w y then (0:ℝ) else 1) := by
    by_cases hP : 0<edgeHeatBathRate p (F w).val y.val
    · simp [good',hP]
    · have he : edgeHeatBathRate p (F w).val y.val=0 :=
        le_antisymm (le_of_not_gt hP) (edge_heat_bath_rate_nonneg p hp.le hp1.le _ _)
      simp [he]
  simpa only [hBad] using ht

end
end JSP960.CriticalQuery.Predictable

