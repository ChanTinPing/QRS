module

public import SATNullSchurNodeData
public import SATNullSchurBasis
@[expose] public section

/-! Integrate the signed coefficients of the Schur-node dual rows on the
actual selected prior. -/

noncomputable section
namespace Response.SATSign
open Finset MeasureTheory Response.SAT

private def basisOrder : List SchurNullBasis :=
  (List.finRange 13).map SchurNullBasis.output ++
    ([(0,1),(1,1),(0,2),(1,2),(2,2),(0,3),(1,3),(2,3),(3,3),(0,4),(1,4),(2,4),(3,4),(4,4)] :
      List (Fin 5×Fin 5)).map (fun p=>.arm p.1 p.2)

def nullSchurNodeBasis (k : ℕ) : SchurNullBasis := basisOrder.getD k (.output 0)

private def nodeBasisBox (k : ℕ) : Box :=
  let b := nullSchurNodeBasisBoxCache.getD k (0,0)
  ⟨b.1,b.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nodeBasisBox_checked : ∀ k : Fin 27,
    nodeBasisBox k.val=nullSchurBasisBox (nullSchurNodeBasis k.val) := by
  decide +kernel

def SchurNullNodeRow.price (row : SchurNullNodeRow) (p : Input) : ℝ :=
  (∑ k∈range 27, (row.coeffUnits.getD k 0:ℝ)*nullSchurBasisRead (nullSchurNodeBasis k) p)/10^12

def SchurNullNodeRow.priceBox (row : SchurNullNodeRow) : Box :=
  nullSchurIntervalSum (fun k => (nodeBasisBox k).scale (row.coeffUnits.getD k 0)) 27

def SchurNullNodeRow.priceOK (row : SchurNullNodeRow) : Bool :=
  decide (row.priceBox.hi≤row.boundUnits*10^5*orbitScale)

theorem SchurNullNodeRow.price_sound (row : SchurNullNodeRow) (h : row.priceOK=true) :
    (∫ p, row.price p ∂nullPriorArms)≤(row.boundUnits:ℝ)/10^7 := by
  have hS : (0:ℝ)<orbitScale := by exact_mod_cast (show 0<orbitScale by decide)
  have hI (k : ℕ) : Integrable
      (fun p => (row.coeffUnits.getD k 0:ℝ)*nullSchurBasisRead (nullSchurNodeBasis k) p) nullPriorArms :=
    (nullSchurBasisRead_integrable _).const_mul _
  have hB : row.priceBox.Holds orbitScale
      (∑ k∈range 27, (row.coeffUnits.getD k 0:ℝ)*(∫ p, nullSchurBasisRead (nullSchurNodeBasis k) p ∂nullPriorArms)) :=
    nullSchurIntervalSum_sound (fun k hk=>by
      rw [nodeBasisBox_checked ⟨k,mem_range.mp hk⟩]
      exact Box.holds_scale (nullSchurBasisBox_sound (nullSchurNodeBasis k)))
  have h' : row.priceBox.hi≤row.boundUnits*10^5*orbitScale := of_decide_eq_true h
  have hU : (row.priceBox.hi:ℝ)≤(row.boundUnits:ℝ)*10^5*orbitScale := by exact_mod_cast h'
  have hSum : (∑ k∈range 27, (row.coeffUnits.getD k 0:ℝ)*
      (∫ p, nullSchurBasisRead (nullSchurNodeBasis k) p ∂nullPriorArms))≤(row.boundUnits:ℝ)*10^5 := by
    apply le_of_mul_le_mul_left _ hS
    exact hB.2.trans (by linarith only [hU])
  unfold SchurNullNodeRow.price
  rw [integral_div,integral_finsetSum _ (fun k _=>hI k)]
  simp_rw [integral_const_mul]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^12)).mpr (by linarith only [hSum])

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullSchurNodeRows2_prices : ∀ r∈nullSchurNodeRows2, r.priceOK=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullSchurNodeRows3_prices : ∀ r∈nullSchurNodeRows3, r.priceOK=true := by
  decide +kernel

/-- Every proper node's signed dual price integrates below its stated
budget. The pointwise polynomial comparison with the response is separate. -/
theorem nullSchurNode_price_budget {row : SchurNullNodeRow} (h : row∈nullSchurNodeRows2 ∨ row∈nullSchurNodeRows3) :
    (∫ p, row.price p ∂nullPriorArms)≤(row.boundUnits:ℝ)/10^7 :=
  row.price_sound (h.elim (nullSchurNodeRows2_prices row) (nullSchurNodeRows3_prices row))

end Response.SATSign
