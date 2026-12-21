module

public import ERHistoryEdgeMix
public import ERHistoryStarPrice
@[expose] public section

/-! The edge price pays at least the two history terms and the
conditional price, up to the loss on mixing the letter pair. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

def directPair (i : H.J × H.J) (x : PairLetters k) (b : Fin 2) :=
  if finTwoEquiv b then t (i.2,x.2) else t (i.1,x.1)

def pairPacket (i : H.J × H.J) :=
  Information.observe (directPair hd hk H t i) (mixPair hk H i)

include hs in
theorem parse_edge :
    parsed K (edgePacket (reflectTag hd hk H) (portLaw hd hk H)) (barePair H)
      (pairPacket hd hk H t) (halfReader hd hk H t K) := by
  intro q
  let V (a : Tag H.J k) := K.likelihood
    (fun b => if finTwoEquiv b then t a.2 else t a.1) q
  refine Eq.trans (b:=avg (portLaw hd hk H) (fun a => V a.val)) ?_ (pair_mix hd hk H hs V)
  unfold avg total
  apply sum_congr rfl
  intro a _
  simp only [Information.weight,edgePacket,halfReader,Reader.remap,Reader.likelihood,V]
  congr 1
  apply prod_congr rfl
  intro b _
  split <;> simp only [reflectTag,Stock.reverse_val hd _
    Prod.swap (symmetric hk H.ν H.U hd H.build hs),Prod.swap]

def pairLoss (i : H.J × H.J) :=
  (∫ z, priorCost (edgeLaw hk z) ∂scalarPair H i) - priorCost (mixPair hk H i)

def fullEdge (i : H.J × H.J) (z : Scalars) :=
  Information.bill K (Information.observe (directPair hd hk H t i) (edgeLaw hk z))

include hs in
theorem edge_lower :
    2 * priorCost H.ν + avg (barePair H) (fun i =>
      ∫ z, fullEdge hd hk H t K i z ∂scalarPair H i) - avg (barePair H) (pairLoss hk H) ≤
    Information.bill (halfReader hd hk H t K)
      (edgePacket (reflectTag hd hk H) (portLaw hd hk H)) := by
  refine le_trans ?_ (fibre_lower _ _ _ _ _ (parse_edge hd hk H t K hs))
  rw [barePair_cost,add_sub_assoc,← SATGraph.avg_sub]
  apply add_le_add_right
  apply Probe.mono
  intro i
  have cmp := blend_lower (scalarPair H i) (edgeLaw hk) (edgeLaw_cont hk) K (directPair hd hk H t i)
  unfold fullEdge pairLoss pairPacket mixPair
  linarith only [cmp]

#print axioms edge_lower
end Response.ERLower.WordKernel
