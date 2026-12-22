module

public import CriticalQueryActualStencilParentRead
@[expose] public section

/-! A reduced-stencil factor is a pointwise-safely-started ordinary
walk, a pinned short edge, or an actual uniformly sampled root.
All stochastic payments at a selected birth use the one real row kernel. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

structure LiteralConnectorGood {F : AbstractOrdinalFIFO} (P : V→FiniteLaw V)
    (c : LiteralConnectorSpec F V) where
  positive : 0<c.cost
  safeStart : c.rootStart=false→∀ x,c.allowed x→
    (2:ℝ)^c.steps*targetReach P c.target c.steps x≤c.cost
  rootParent : c.rootStart=true→F.parent c.anchor=none
  rootTrivial : c.rootStart=true→c.steps=0
  rootCost : c.rootStart=true→2/(Fintype.card V:ℝ)≤c.cost

def LiteralConnectorSpec.value {F : AbstractOrdinalFIFO} (c : LiteralConnectorSpec F V)
    (P : V→FiniteLaw V) (d : V) (ls : List V) : ℝ :=
  connectorStateValue P c.target 2 c.cost (c.register d ls)

theorem literal_connector_value_notouched {F : AbstractOrdinalFIFO} (P : V→FiniteLaw V)
    (c : LiteralConnectorSpec F V) (hC : LiteralConnectorGood P c) (d : V) (ls : List V) (x : V)
    (hNo : ¬c.touches ls.length) :
    c.value P d (ls++[x])≤c.value P d ls := by
  by_cases hA : c.anchor=ls.length
  · have hf : c.rootStart=false := by cases e : c.rootStart <;> simp_all [LiteralConnectorSpec.touches]
    unfold LiteralConnectorSpec.value
    rw [literal_connector_register_anchor c d ls x hA,
      literal_connector_register_waiting c d ls hA.ge]
    by_cases h : c.allowed x
    · rw [ite_eq_left h]
      change connectorPotential P c.target 2 c.cost c.steps x≤1
      unfold connectorPotential
      exact (div_le_iff₀ hC.positive).mpr (by simpa only [one_mul] using hC.safeStart hf x h)
    · simp only [ite_eq_right h,connectorStateValue,zero_le_one]
  · have hTail : ∀ i : Fin c.steps,c.chain.vertex i.succ≠ls.length :=
      fun i hi=>hNo (Or.inr ⟨i,hi⟩)
    unfold LiteralConnectorSpec.value
    rw [literal_connector_register_passive c d ls x hA hTail]

theorem literal_connector_value_sample_root {F : AbstractOrdinalFIFO} (P : V→FiniteLaw V)
    (c : LiteralConnectorSpec F V) (hC : LiteralConnectorGood P c) (d : V) (ls : List V)
    (hA : c.anchor=ls.length) (hR : c.rootStart=true)
    (U : Finset V) (hU : U.Nonempty)
    (hAtom : ∀ x,(uniformRootLaw U hU).mass x≤2/(Fintype.card V:ℝ)) :
    pathMean (uniformRootLaw U hU) (fun x=>c.value P d (ls++[x]))≤c.value P d ls := by
  classical
  unfold LiteralConnectorSpec.value
  rw [literal_connector_register_waiting c d ls hA.ge]
  simp only [connectorStateValue]
  have hb (x : V) :
      connectorStateValue P c.target 2 c.cost (c.register d (ls++[x]))≤
        (if x=c.target then 1/c.cost else 0) := by
    rw [literal_connector_register_anchor c d ls x hA,hC.rootTrivial hR]
    by_cases hx : c.allowed x
    · rw [ite_eq_left hx]
      simp only [connectorStateValue,connector_terminal]
      rfl
    · rw [ite_eq_right hx]
      simp only [connectorStateValue]
      split
      · exact div_nonneg (by norm_num) hC.positive.le
      · exact le_rfl
  have hSum : (∑ x,(uniformRootLaw U hU).mass x*(if x=c.target then 1/c.cost else 0))=
      (uniformRootLaw U hU).mass c.target/c.cost := by
    simp only [mul_ite,mul_zero,←sum_filter,filter_eq',mem_univ,ite_true,sum_singleton,mul_one_div]
  change pathMean (uniformRootLaw U hU) (fun x=>connectorStateValue P c.target 2 c.cost
      (c.register d (ls++[x])))≤_
  unfold pathMean
  apply (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hb x) ((uniformRootLaw U hU).nonneg x))).trans
  rw [hSum]
  exact (div_le_iff₀ hC.positive).mpr (by simpa only [one_mul] using (hAtom c.target).trans (hC.rootCost hR))

theorem literal_connector_value_sample_child {F : AbstractOrdinalFIFO}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hN : ∀ x,(neighbors G x).Nonempty)
    (c : LiteralConnectorSpec F V) (hC : LiteralConnectorGood (ordinaryNeighborLaw G hN) c)
    (d : V) (ls : List V) (p : V) (B : Finset V) (hB : B.Nonempty)
    (hSub : B⊆neighbors G p) (hRatio : (neighbors G p).card≤(2:ℝ)*(B.card:ℝ))
    (i : Fin c.steps) (hI : c.chain.vertex i.succ=ls.length)
    (hP : ls.getD (c.chain.vertex i.castSucc) d=p) :
    pathMean (uniformRootLaw B hB) (fun x=>c.value (ordinaryNeighborLaw G hN) d (ls++[x]))≤
      c.value (ordinaryNeighborLaw G hN) d ls := by
  let P := ordinaryNeighborLaw G hN
  have hOld : c.register d ls=if c.allowed (ls.getD c.anchor d) then
        .active (c.steps-i.val) p else .failed := by
    simpa only [hP] using (literal_connector_register_active_advance c d ls p i hI).1
  have hNew (x : V) : c.register d (ls++[x])=if c.allowed (ls.getD c.anchor d) then
        .active (c.steps-(i.val+1)) x else .failed :=
    (literal_connector_register_active_advance c d ls x i hI).2
  have hS : c.steps-i.val=(c.steps-(i.val+1))+1 := by have hh:=i.isLt; omega
  unfold LiteralConnectorSpec.value
  simp_rw [hOld,hNew]
  by_cases h : c.allowed (ls.getD c.anchor d)
  · simp only [ite_eq_left h,hS]
    exact physical_literal_one_neighbor_factor G hN p c.target B hB hSub 2 c.cost (by norm_num)
      hC.positive hRatio (c.steps-(i.val+1))
  · simp only [ite_eq_right h,connectorStateValue,pathMean,mul_zero,sum_const_zero,le_refl]

#print axioms literal_connector_value_sample_child
#print axioms literal_connector_value_sample_root
end
end JSP960.CriticalQuery.FixedSample
