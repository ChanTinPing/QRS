module

public import TrueFourCycleIndependentOffFreshCanonicalConeRealProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- The source of the actual relative integrand: one regular
product estimate on genuine visited rows + two ordinary raw-hit
allowances. Suitable for substitution under the exact native
coefficient integral at horizon one. -/
theorem off_fresh_actual_cone_density_relative
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] (N d : ℕ) (e : Edge) (he : e∈g) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p)
    (hmn : ¬DegreeGateClockCone m n) (hDM : N+m.1.length+1≤d) (hDN : N+n.1.length+1≤d)
    (C : DegreeGateWordOffer→ℝ) (s h δ ρ : ℝ) (hs : s∈Set.Icc 0 1)
    (hM : DegreeGatePositiveSpine C s m.1) (hN : DegreeGatePositiveSpine C s n.1)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2)
    (hType : ∀ o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n,o.2≠τ.1)
    (hRow : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer),Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      let K := degreeGateEdgeCatalog T
      |(∏ q∈(K.offers r.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j r.1 q t).toReal))-
        degreeGateModelQ h t|≤δ*degreeGateModelQ h t)
    (hHit : ∀ j≥N,∀ (r : CutEdge g) (q : CutFace T),q∈(physicalCatalog g T hT).offers r→
      ∀ t∈Set.Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
          j r.1 q.1 t).toReal≤ρ) :
    let U := degreeGateDirectRoster T d e p
    let K := degreeGateEdgeCatalog T
    let O := offFreshCompleteConeRoster U e m n
    let P := degreeGatePositiveSelected U m n
    let B (o : DegreeGateWordOffer) := {z : ↥U // DegreeGateClockCone o z.1}
    let time (o : DegreeGateWordOffer) := degreeGateIncoming C s o.1
    let hit o := K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
      (d-o.1.length-1) (degreeGateWordEnd e o.1) o.2 (time o)
    let R (o : DegreeGateWordOffer) :=
      if o=m ∨ o=n then 1-hit o else
        (Measure.pi fun z : B o=>degreeGateMarkedClock τ.1 a m n z.1.1)
          {x | degreeGateFiniteConeFailure T d e
            (degreeGateRestrictedTapeExtend (fun z : B o=>z.1.1) x) (time o) o}
    let M := degreeGateModelQ h s * ∏ q∈P,(degreeGateModelQ h (C q))^2
    |(∏ o∈O,R o).toReal-M|≤
      (Real.exp (2*((degreeGateVisitWords U e m n).card:ℝ)*δ)-1+2*ρ)*M := by
  intro U K O P B time hit R M
  have hRow' := off_fresh_actual_regular_rows_apply g T hT τ a N d e he p m n hm hn
    hDM hDN C s h δ hs hM hN hδ₀ hδ₁ hRow
  have hL := off_fresh_actual_named_hit_from_uniform g T hT τ a N d e he p m hm hDM C s ρ hs hM hHit
  have hR := off_fresh_actual_named_hit_from_uniform g T hT τ a N d e he p n hn hDN C s ρ hs hN hHit
  have hUnit (o) : (1-(hit o).toReal)∈Set.Icc (0:ℝ) 1 := by
    have hp : (hit o).toReal≤1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (gated_regular_hit_le_one K _ _ _ _ _)
    exact ⟨sub_nonneg.mpr hp,sub_le_self _ ENNReal.toReal_nonneg⟩
  have hCut (o) (ho : (hit o).toReal≤ρ) : |(1-(hit o).toReal)-1|≤ρ := by
    rw [show 1-(hit o).toReal-1= -(hit o).toReal by ring,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ho
  have hE := off_fresh_canonical_cone_real_product T d e p τ.1 a m n hmn time hType
  change |(∏ o∈O,R o).toReal-M|≤_
  rw [hE]
  have hM₀ : 0≤M := by unfold M degreeGateModelQ; positivity
  have h := off_fresh_attach_two_terminal_errors _ M (1-(hit m).toReal) (1-(hit n).toReal)
    1 (Real.exp (2*((degreeGateVisitWords U e m n).card:ℝ)*δ)-1) ρ
    hM₀ (by norm_num) (hUnit m) (hUnit n) ⟨hCut m hL,hCut n hR⟩ hRow'
  simpa only [one_mul] using h

#print axioms off_fresh_actual_cone_density_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
