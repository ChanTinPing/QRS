module

public import CriticalQueryActualLateNativeReferenceForestTFNormalizer
public import CriticalQueryReferenceFIFOPositive
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem reference_triangle_veto_positive_fin (r : ℕ) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    0<eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin r))) := by
  let x : Finset (Fin r)→Bool := fun _=>false
  have hX : erTriangleFree (univ : Finset (Fin r)) x := by
    intro A hA h
    have hM := triangleMask_card hA
    obtain ⟨e,he⟩ := card_pos.mp (show 0<(triangleMask A).card by rw [hM]; decide)
    exact Bool.false_ne_true (h e he)
  exact eventProb_of_positive_atom _ _ x hX (er_bit_atom_positive hq h1 x)

theorem reference_forest_veto_ratio_lower (r k : ℕ) (hr : 3≤r) (hk : 2≤k)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hc : (r:ℝ)*q≤1) (ht : (k:ℝ)*q<1) :
    let c := (r:ℝ)*q
    let t := (k:ℝ)*q
    let e := (1/2+Real.exp (1/6))/(r:ℝ)
    Real.exp (Real.log (1-t)/2+t/2+t^2/4+c^3/6-2/(k:ℝ)^2-e) ≤
    eventProb (bitField (E:=Finset (Fin k)) q hq.le h1.le)
        (fun x=>(referenceRosterGraph (univ : Finset (Fin k)) x).IsAcyclic) /
      eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
        (erTriangleFree (univ : Finset (Fin r))) := by
  intro c t e
  have hN := reference_forest_raw_exp_lower k hk q hq.le h1 ht
  have hD := reference_TF_normalizer_exp_upper r hr q hq.le h1 hc
  have hD0 := reference_triangle_veto_positive_fin r q hq h1
  let a := Real.log (1-t)/2+t/2+t^2/4-2/(k:ℝ)^2
  let b := -c^3/6+e
  rw [show Real.log (1-t)/2+t/2+t^2/4+c^3/6-2/(k:ℝ)^2-e=a-b by unfold a b; ring,
    Real.exp_sub]
  exact div_le_div₀ (eventProb_nonneg _ _) hN hD0 hD

#print axioms reference_forest_veto_ratio_lower
end
end JSP960.CriticalQuery.FixedSample
