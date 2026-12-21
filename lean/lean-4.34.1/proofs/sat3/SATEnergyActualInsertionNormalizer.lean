module

public import SATEnergyActualNorthState
public import SATEnergyAppendedOpposite
@[expose] public section

/-!
# The true compatibility denominator after inserting one physical clause

Appending the two actual bare branches multiplies the opposite no-hit
product by (1-xz) and never changes the same-sign product. The factor
relating the two real selection probabilities is (1-xzV).
-/
noncomputable section
open scoped Classical BigOperators
open Finset Response.ER
namespace Response.SATModel.EnergyBridge

theorem appendOpposite_trueA (p : WholeStar) (e : WholeClauseHalf) :
    trueRoundA (gatherStar (appendOpposite p e)) =
      trueRoundA (gatherStar p)*(1-(e.1 0).val*(e.2 0).val) := by
  let n := p.1.1
  let ratio : WholeClauseHalf → ℝ := fun c => 1-(c.1 0).val*(c.2 0).val
  let f : Fin (n+1) → WholeClauseHalf := Fin.lastCases e p.1.2
  change (∏ i,ratio (f i)) = (∏ i,ratio (p.1.2 i)) * ratio e
  rw [Fin.prod_univ_castSucc]
  simp only [f,Fin.lastCases_castSucc,Fin.lastCases_last]
  rfl

theorem appendOpposite_trueD (p : WholeStar) (e : WholeClauseHalf) :
    trueRoundD (gatherStar (appendOpposite p e)) = trueRoundD (gatherStar p) := rfl

theorem appendOpposite_normalizer (p : WholeStar) (e : WholeClauseHalf) (hp : goodBare (gatherStar p)) :
    windowNormalizer (gatherStar (appendOpposite p e)) = windowNormalizer (gatherStar p) *
      (1-(e.1 0).val*(e.2 0).val*fieldV (trueRoundA (gatherStar p)) (trueRoundD (gatherStar p))) := by
  change fieldW (trueRoundA (gatherStar (appendOpposite p e))) (trueRoundD (gatherStar (appendOpposite p e))) = _
  rw [appendOpposite_trueA,appendOpposite_trueD]
  exact fieldW_insert _ _ _ (ne_of_gt (visibleOneNormalizer_pos _ hp))

#print axioms appendOpposite_normalizer
end Response.SATModel.EnergyBridge
