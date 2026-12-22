module

public import TrueFourCycleIndependentOffFreshRelativeLIntegral
public import TrueFourCycleIndependentOffFreshNativeNoExtraAtomLift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Exact decomposition of the canonical cone product into the
ordinary regular part and both named terminal failure factors.
The caller supplies the absence of *extra off-row roots* of τ, not
absence of every τ descendant of a private branch. -/
theorem off_fresh_canonical_cone_real_product
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)] (m n : DegreeGateWordOffer)
    (hmn : ¬DegreeGateClockCone m n)
    (time : DegreeGateWordOffer→ℝ)
    (hType : ∀ o∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n,o.2≠τ) :
    let U := degreeGateDirectRoster T d e p
    let K := degreeGateEdgeCatalog T
    let O := offFreshCompleteConeRoster U e m n
    let B (o : DegreeGateWordOffer) := {z : ↥U // DegreeGateClockCone o z.1}
    let hit o := K.gatedRegularHit (degreeGateFixedTypeClock τ a)
      (d-o.1.length-1) (degreeGateWordEnd e o.1) o.2 (time o)
    let R (o : DegreeGateWordOffer) :=
      if o=m ∨ o=n then 1-hit o else
        (Measure.pi fun z : B o=>degreeGateMarkedClock τ a m n z.1.1)
          {x | degreeGateFiniteConeFailure T d e
            (degreeGateRestrictedTapeExtend (fun z : B o=>z.1.1) x) (time o) o}
    ((∏ o∈O,R o).toReal) =
      (∏ o∈degreeGateMixedOff U e m n,(1-(hit o).toReal)) *
        ((1-(hit m).toReal)*(1-(hit n).toReal)) := by
  intro U K O B hit R
  let V := degreeGateMixedOff U e m n
  have hNe : m≠n := fun h=>hmn (Or.inl h)
  have hM : m∉V := fun h=>(mem_filter.mp h).2.2.1 (Or.inl rfl)
  have hN : n∉V := fun h=>(mem_filter.mp h).2.2.2 (Or.inl rfl)
  have hM' : m∉insert n V := fun h=>((mem_insert.mp h).elim hNe hM)
  have hRO : ∀ o∈V,R o=1-hit o := by
    intro o ho
    have hNo : ¬(o=m ∨ o=n) := fun h=>h.elim
      (fun h=>hM (h ▸ ho)) (fun h=>hN (h ▸ ho))
    dsimp only [R]
    rw [ite_eq_right hNo]
    have h := off_fresh_ordinary_cone_atom_factor T d e p m n o ho τ a (time o)
    simpa only [hType o ho,ite_false,one_mul,Prod.eta] using h
  have hR : (∏ o∈O,R o) = (1-hit m)*(1-hit n)*(∏ o∈V,(1-hit o)) := by
    change (∏ o∈insert m (insert n V),R o)=_
    rw [Finset.prod_insert hM',Finset.prod_insert hN,
      Finset.prod_congr rfl hRO]
    simp [R,mul_assoc]
  have hOne (o) : (1-hit o).toReal=1-(hit o).toReal := by
    rw [ENNReal.toReal_sub_of_le (gated_regular_hit_le_one K _ _ _ _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hR,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_prod]
  simp_rw [hOne]
  rw [mul_comm]

#print axioms off_fresh_canonical_cone_real_product
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
