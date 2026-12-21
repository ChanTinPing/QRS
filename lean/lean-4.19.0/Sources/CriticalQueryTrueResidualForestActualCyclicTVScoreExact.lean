module

public import CriticalQueryTrueResidualForestActualCyclicScore
public import CriticalQueryTrueResidualForestActualCanonicalRelabelLaw
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {X V : Type*} [Fintype V] [LinearOrder V] [DecidableEq X]

set_option maxHeartbeats 1400000 in
theorem native_cyclic_forest_TV_local_score_exact
    (G : SimpleGraph X) [DecidableRel G.Adj] (U P J : Finset X)
    (Q : Finset X→ℝ) (bad : Finset X→Prop) (R eH eC : ℝ) (hR : 0≤R) (d m : ℕ)
    (q : ℝ) (hq : 0<q) (h1 : q<1)
    [Fintype (ForestPhysicalRetained (V:=V) U G (fun A=>A.IsAcyclic))]
    (W : FiniteLaw (ForestPhysicalRetained (V:=V) U G (fun A=>A.IsAcyclic))) :
    let a := @forestCanonicalLeft V _
    let b := @forestCanonicalRight V _
    let F := forestCanonicalRetainedDecode (V:=V) U G
    let S := fun f=>J∪(univ : Finset V).image f.val
    let Q₀ := fun f=>Q ((P∪J)∪(univ : Finset V).image f.val)
    let bad₀ := fun f=>bad ((P∪J)∪(univ : Finset V).image f.val) ∨
      (∃ x,(forestGraphicGraph a b (F f).val).degree x>d) ∨
      (∃ x,m<(forestComponentVertices ((forestGraphicGraph a b (F f).val).connectedComponentMk x)).card)
    EventTVBound (mapLaw W F).mass (forestCanonicalLaw V q hq h1).mass (Real.sqrt (
      1296*R*mean W (fun f=>(Q₀ f)^2)+
      72*(2*eH+4*eC)^2*mean W (fun f=>forestActualCubicMass a b (F f).val)+
      36*R*mean W (fun f=>if bad₀ f then 1 else 0))) →
    halfMassL1 (mapLaw W (forestCanonicalDirected ∘ F))
      (mapLaw (forestCanonicalLaw V q hq h1) forestCanonicalDirected) ≤
    Real.sqrt (pathMean W (fun f=>nativeCyclicPhysicalLocalScore G
      (fun S=>Q (P∪S)) (fun S=>bad (P∪S)) R eH eC d m (S f))) := by
  classical
  intro a b F S Q₀ bad₀ h
  have hc := forest_directed_halfMassL1_of_event (mapLaw W F) (forestCanonicalLaw V q hq h1) _ h
  rw [map_comp_law] at hc
  refine hc.trans (Real.sqrt_le_sqrt ?_)
  let A := 1296*R
  let B := 72*(2*eH+4*eC)^2
  let C := 36*R
  let n := fun f=>A*(Q₀ f)^2+B*forestActualCubicMass a b (F f).val+C*(if bad₀ f then 1 else 0)
  have hn : A*mean W (fun f=>(Q₀ f)^2)+B*mean W
      (fun f=>forestActualCubicMass a b (F f).val)+C*mean W (fun f=>if bad₀ f then 1 else 0)=
      pathMean W n := by
    unfold mean pathMean n
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  rw [show 1296*R=A from rfl,show (72*(2*eH+4*eC)^2)=B from rfl,show 36*R=C from rfl,hn]
  unfold pathMean
  apply sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_left _ (W.nonneg _)
  have hh := native_cyclic_forest_local_score_bound G U P J Q bad R eH eC hR d m f
  dsimp only at hh
  exact hh

#print axioms native_cyclic_forest_TV_local_score_exact
end
end JSP960.CriticalQuery.FixedSample
