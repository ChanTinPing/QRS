module

public import CriticalQueryReferenceFIFOPositive
public import CriticalQueryTrueResidualForestActualRosterERChart
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section
variable {W : Type*} [LinearOrder W]

theorem forest_acyclic_no_triangle {X : Type*} (G : SimpleGraph X) (h : G.IsAcyclic) :
    NoTriangle G := by
  intro a b c hab hac hbc
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hac.symm .nil))
  apply h p
  apply (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
  constructor
  · rw [Walk.isPath_def]
    simp [Walk.support,hab.ne,hac.ne,hbc.ne,hac.ne.symm,hab.ne.symm]
  · simp [Walk.edges,Sym2.eq_iff,hab.ne,hac.ne,hbc.ne,hac.ne.symm,hab.ne.symm,hbc.ne.symm]

theorem forest_roster_acyclic_veto (U : Finset W) (y : ↥(U.powersetCard 2)→Bool)
    (hA : (forestRosterBitGraph U y).IsAcyclic) :
    erTriangleFree U (nativeExtendRosterEdgeBits U y) := by
  intro t ht hp
  obtain ⟨hU,hCard⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hCard
  have ha : a∈U := hU (by rw [he]; simp)
  have hb : b∈U := hU (by rw [he]; simp)
  have hc : c∈U := hU (by rw [he]; simp)
  have hAdj (x y' : ↥U) (hne : x.val≠y'.val) (hxt : x.val∈t) (hyt : y'.val∈t) :
      (forestRosterBitGraph U y).Adj x y' := by
    exact ⟨x.property,y'.property,hne,
      hp _ (mem_powersetCard.mpr ⟨by simp [insert_subset,hxt,hyt],card_pair hne⟩)⟩
  exact forest_acyclic_no_triangle _ hA ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    (hAdj ⟨a,ha⟩ ⟨b,hb⟩ hab (by rw [he]; simp) (by rw [he]; simp))
    (hAdj ⟨a,ha⟩ ⟨c,hc⟩ hac (by rw [he]; simp) (by rw [he]; simp))
    (hAdj ⟨b,hb⟩ ⟨c,hc⟩ hbc (by rw [he]; simp) (by rw [he]; simp))


theorem forest_roster_empty_bits_acyclic (U : Finset W) :
    (forestRosterBitGraph U (fun _=>false)).IsAcyclic := by
  rw [forest_roster_bit_graph_exact]
  have h : (univ : Finset (ForestCanonicalEdge ↥U)).filter (fun _=>false=true)=∅ := by ext v; simp
  rw [h]
  exact forest_graphic_empty (@forestCanonicalLeft ↥U _) (@forestCanonicalRight ↥U _)

theorem forest_roster_reference_acyclic_positive (U : Finset W) (q : ℝ)
    (hq : 0<q) (hq1 : q<1) :
    0<eventProb (bitField (E:=↥(U.powersetCard 2)) q hq.le hq1.le)
      (fun y=>erTriangleFree U (nativeExtendRosterEdgeBits U y) ∧ (forestRosterBitGraph U y).IsAcyclic) := by
  let y : ↥(U.powersetCard 2)→Bool := fun _=>false
  have hA := forest_roster_empty_bits_acyclic U
  have hS : erTriangleFree U (nativeExtendRosterEdgeBits U y) ∧ (forestRosterBitGraph U y).IsAcyclic :=
    ⟨forest_roster_acyclic_veto U y hA,hA⟩
  have hm : 0<(bitField q hq.le hq1.le).mass y := by
    unfold bitField
    exact prod_pos (fun _ _=>sub_pos.mpr hq1)
  exact eventProb_of_positive_atom (bitField (E:=↥(U.powersetCard 2)) q hq.le hq1.le)
    (fun x=>erTriangleFree U (nativeExtendRosterEdgeBits U x) ∧ (forestRosterBitGraph U x).IsAcyclic) y hS hm

#print axioms forest_roster_acyclic_veto
end
end JSP960.CriticalQuery.Predictable

