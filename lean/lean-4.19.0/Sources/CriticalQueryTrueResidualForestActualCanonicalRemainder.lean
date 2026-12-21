module

public import CriticalQueryTrueResidualForestActualCanonicalBad
public import CriticalQueryTrueResidualForestActualCubicRoot
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Poissonization
open scoped Classical
noncomputable section
variable {V X : Type*} [LinearOrder V] [Fintype V] [Fintype X] [DecidableEq X]

set_option maxHeartbeats 1700000 in
theorem forest_canonical_remainder_sparse_eventTV
    (p r : ℝ) (hp : 0<p) (hp4 : p≤1/4) (hr : (Fintype.card V:ℝ)≤r)
    (hSparse : p*(Fintype.card V:ℝ)≤2)
    (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (P : FiniteLaw (ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic)))
    (c : ℝ) (hc : 0<c) (hUniform : ∀ w,P.mass w=c)
    (B : ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic)→Prop)
    (D : ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic)→CanonicalForestState V→ℝ)
    (Q : ForestPhysicalRetained R G (fun A : SimpleGraph V=>A.IsAcyclic)→ℝ)
    (eH eC : ℝ) (heH : 0≤eH) (heC : 0≤eC) (hQ : ∀ w,0≤Q w) :
    let a := @forestCanonicalLeft V _
    let b := @forestCanonicalRight V _
    let F := forestCanonicalRetainedDecode (V:=V) R G
    (∀ w y,0<edgeHeatBathRate p (F w).val y.val→¬B w→Q w≤1/2 →
      let H := forestPhysicalEditHole a b R G (F w).val y.val w.val
      let U := forestEditRegion a b (F w).val y.val
      let q := D w y/(H.card:ℝ)
      0<H.card ∧ 0<D w y ∧ |q-p|≤p*Q w ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b (F w).val) U (D w y) q eH eC ∧
      forestLocalShapeBudget H G (forestGraphicGraph a b y.val) U (D w y) q eH eC) →
    let q := edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp
      (lt_of_le_of_lt hp4 (by norm_num))
    EventTVBound (mapLaw P F).mass q.mass (√(
      648*r*mean P (fun w=>(Q w)^2)+
      72*(2*eH+4*eC)^2*mean P (fun w=>forestActualCubicMass a b (F w).val)+
      18*r*mean P (fun w=>if B w then 1 else 0))) := by
  dsimp only
  intro hBudget
  let a := @forestCanonicalLeft V _
  let b := @forestCanonicalRight V _
  let F := forestCanonicalRetainedDecode (V:=V) R G
  let δ := fun w=>min (Q w) (1/2)
  let good := fun w (_ : CanonicalForestState V)=>¬B w ∧ Q w≤1/2
  let L := 2*eH+4*eC
  have hδ (w) : 0≤δ w := le_min (hQ w) (by norm_num)
  have hδ2 (w) : δ w≤1/2 := min_le_right _ _
  have hCubic (w) : 0≤forestActualCubicMass a b (F w).val := by
    rw [forest_actual_cubic_mass_root_sq]
    positivity
  let bad := fun w=>∑ y : CanonicalForestState V,edgeHeatBathRate p (F w).val y.val*(if good w y then (0:ℝ) else 1)
  have hBad (w) : 0≤bad w := by
    apply sum_nonneg
    intro y _
    exact mul_nonneg (edge_heat_bath_rate_nonneg p hp.le (by linarith only [hp4]) _ _)
      (by split <;> norm_num)
  have hB0 (w) : bad w≤3*r*((if B w then 1 else 0)+4*(Q w)^2) := by
    unfold bad
    have hp1 : p≤1 := hp4.trans (by norm_num)
    have he := forest_canonical_bad_rate p r (Q w) (F w) hp.le hp1 hr hSparse (hQ w) (B w)
      (good w) (fun _ _ hB hQ=>⟨hB,hQ⟩)
    refine le_trans ?_ he
    apply sum_le_sum
    intro y _
    by_cases hg : good w y <;> simp [hg]
  have hF := forest_physical_remainder_eventTV a b forest_canonical_edge_injective (fun i=>i.property.ne)
    p hp hp4 R G (fun A : SimpleGraph V=>A.IsAcyclic) F (forest_canonical_retained_decode_iff R G)
    (fun x=>x.property) P c hc hUniform (Fintype.card V) (fun w=>forest_canonical_state_card_bound (F w))
    good D δ eH eC heH heC hδ hδ2 (by
      intro w y hr hg
      have h := hBudget w y hr hg.1 hg.2
      have he : δ w=Q w := min_eq_left hg.2
      simpa only [he] using h)
  have hTV := forest_physical_sparse_remainder_bill a b forest_canonical_edge_injective p L hp.le hp4 hSparse
    P δ (fun w=>forestActualCubicMass a b (F w).val) bad hCubic hBad
  intro event
  refine (hF event).trans (hTV.trans ?_)
  apply Real.sqrt_le_sqrt
  have hδQ : mean P (fun w=>(δ w)^2)≤mean P (fun w=>(Q w)^2) := by
    unfold mean
    apply sum_le_sum
    intro w _
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hδ w) (min_le_left _ _) 2) (P.nonneg w)
  have hδMean : 0≤mean P (fun w=>(δ w)^2) := by
    exact sum_nonneg (fun w _=>mul_nonneg (P.nonneg w) (sq_nonneg _))
  have hM1 := mul_le_mul (show 576*(Fintype.card V:ℝ)≤576*r from
    mul_le_mul_of_nonneg_left hr (by norm_num)) hδQ hδMean (by have hr0 : 0≤r := (Nat.cast_nonneg (Fintype.card V)).trans hr; positivity : 0≤576*r)
  have hBmean : mean P bad≤3*r*(mean P (fun w=>if B w then 1 else 0)+4*mean P (fun w=>(Q w)^2)) := by
    unfold mean
    have h := sum_le_sum (s:=univ) (fun w _=>mul_le_mul_of_nonneg_left (hB0 w) (P.nonneg w))
    refine h.trans_eq ?_
    calc
      _ = ∑ w,(3*r)*(P.mass w*(if B w then 1 else 0)+4*(P.mass w*Q w^2)) := by
        apply sum_congr rfl
        intro w _
        ring
      _ = _ := by rw [←mul_sum,sum_add_distrib,←mul_sum]
  change 576*(Fintype.card V:ℝ)*mean P (fun w=>(δ w)^2)+
    72*L^2*mean P (fun w=>forestActualCubicMass a b (F w).val)+6*mean P bad ≤ _
  have hB6 := mul_le_mul_of_nonneg_left hBmean (show (0:ℝ)≤6 by norm_num)
  change _≤648*r*mean P (fun w=>(Q w)^2)+
    72*L^2*mean P (fun w=>forestActualCubicMass a b (F w).val)+18*r*mean P (fun w=>if B w then 1 else 0)
  have hh := add_le_add (add_le_add_right hM1 (72*L^2*mean P (fun w=>forestActualCubicMass a b (F w).val))) hB6
  exact hh.trans_eq (by ring)

#print axioms forest_canonical_remainder_sparse_eventTV
end
end JSP960.CriticalQuery.Predictable
