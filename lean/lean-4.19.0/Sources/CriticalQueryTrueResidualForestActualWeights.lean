module

public import CriticalQueryTrueResidualForestActualHoleFibers
public import CriticalQueryTrueResidualForestGuardedEnergy
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {Ω α β Q X : Type*}
  [Fintype Ω] [Fintype α] [Fintype Q]
  [DecidableEq α] [DecidableEq β] [DecidableEq X]

/-- Exact switch density in a fixed exterior; the residual host is
shared, and the prefactor is independent of the compared shape. The
input equivalence identifies the queried exterior with its actual roster. -/
theorem forest_uniform_exterior_physical_weight (P : FiniteLaw Ω) (F : Ω→α)
    (Xext : α→α→Ω→β) (q : FiniteLaw α) (x y : α) (z : β)
    (c Z o : ℝ) (hUniform : ∀ ω,P.mass ω=c) (hZ : 0<Z) (ho : 0<o)
    (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (t : ForestShape) (S : SimpleGraph (ForestPosition t⊕Q)) (B : SimpleGraph Q)
    (hA : ∀ i j, S.Adj (.inl i) (.inl j) ↔ (forestShapeGraph t).Adj i j)
    (hB : ∀ i j, S.Adj (.inr i) (.inr j) ↔ B.Adj i j)
    (hNo : ∀ i j, ¬S.Adj (.inl i) (.inr j))
    (e : Q→X) (he : ForestExactAssign R G B e)
    (hq : q.mass x=Z*o^t.edges)
    (fib : {ω : Ω // F ω=x ∧ Xext x y ω=z} ≃
      { f : ForestPosition t⊕Q→X // ForestExactAssign R G S f ∧
        ∀ j,f (.inr j)=e j }) :
    let H := residualClosedHole G R (univ.image e)
    exteriorRootMass P F Xext q x y z = (c/Z)*forestInducedCount H G t none ∅/o^t.edges := by
  rw [forest_uniform_exterior_mass_card P F Xext q c hUniform x y z,Nat.card_congr fib,hq]
  rw [forest_actual_exterior_count_eq_induced R G t S B hA hB hNo e he]
  field_simp [hZ.ne',ho.ne']

end
end JSP960.CriticalQuery.Predictable

