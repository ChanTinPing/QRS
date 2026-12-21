module

public import ERScalarFees
public import ERScalarSlot
public import ERScalarSocket
@[expose] public section

/-! Price identities relative to the two independent input
experiments. Both use exactly the same slot cost. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

def relStar (i : Fin n → H.J) (u : Inputs n) :=
  Information.relativePrice K (Information.observe (direct hd hk H t i) (conditional hk u))
    (fun b => slot hd hk H t K (i b) (u b))

def pairBase (i : H.J × H.J) (z : Scalars) (b : Fin 2) :=
  if finTwoEquiv b then slot hd hk H t K i.2 z.2 else slot hd hk H t K i.1 z.1

def relEdge (i : H.J × H.J) (z : Scalars) :=
  Information.relativePrice K (Information.observe (directPair hd hk H t i) (edgeLaw hk z))
    (pairBase hd hk H t K i z)

include strict in
theorem relStar_eq (i : Fin (n+1) → H.J) (u : Inputs (n+1)) :
    relStar hd hk H t K i u =
      Information.bill K (Information.observe (direct hd hk H t i) (conditional hk u)) -
        ∑ b, socketTest hk H (secondCost hk H (slotCost hd hk H t K)) b i u := by
  unfold relStar
  rw [Information.relative_split K _ (fun b => slot hd hk H t K (i b) (u b))
    (fun b => slot_pos hd hk H t K strict _ _)]
  apply (eq_sub_iff_add_eq).mpr
  congr 1
  apply sum_congr rfl
  intro b _
  exact (single_slot hk H (slotCost hd hk H t K) i u b).symm

include strict in
theorem relEdge_eq (i : H.J × H.J) (z : Scalars) :
    relEdge hd hk H t K i z = fullEdge hd hk H t K i z -
      (firstCost hk H (slotCost hd hk H t K) i.1 z +
        secondCost hk H (slotCost hd hk H t K) i.2 z) := by
  have pos (b q) : 0 < pairBase hd hk H t K i z b q := by
    unfold pairBase
    split <;> exact slot_pos hd hk H t K strict _ _ _
  unfold relEdge fullEdge
  rw [Information.relative_split K _ _ pos,← finTwoEquiv.symm.sum_comp,Fintype.sum_bool]
  apply (eq_sub_iff_add_eq).mpr
  simp only [pairBase,directPair,Information.observe,Equiv.apply_symm_apply,
    Bool.false_eq_true,↓reduceIte]
  unfold firstCost secondCost slotCost
  ac_rfl

#print axioms relStar_eq
#print axioms relEdge_eq
end Response.ERLower.WordKernel
