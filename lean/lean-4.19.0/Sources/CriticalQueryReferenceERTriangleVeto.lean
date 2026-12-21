module

public import CriticalQueryReferenceERTriangleGeometry
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def erTriangleFree (R : Finset V) (x : Finset V→Bool) : Prop :=
  avoids (fun t => allPresent (triangleMask t)) (triangleRoster R) x

set_option maxHeartbeats 2500000 in
/-- The true probability of the triangle veto on a complete subset of
an iid-edge graph is in a uniform finite envelope. Distinct triangles
interact only when their masks share an edge, not just a vertex. -/
theorem er_triangle_free_product_approx (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    |eventProb (bitField (E:=Finset V) q hp hq) (erTriangleFree R)-
        (1-q^3)^R.card.choose 3|≤(R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6) := by
  classical
  let A := fun t : Finset V => allPresent (triangleMask t)
  let S := triangleRoster R
  let Nbd := triangleNbrs R
  let p := bitField (E:=Finset V) q hp hq
  have hS : S.card=R.card.choose 3 := card_powersetCard _ _
  have hA (i : Finset V) (hi : i∈S) : eventProb p (A i)=q^3 := by
    rw [eventProb_all_present,triangleMask_card hi]
  have h :=
    veto_product_approx p A Nbd S (q^5+q^6) (3*R.card) (by positivity)
      (fun i hi => triangleNbrs_card hi) (by
        intro i hi j hj hN _
        have H : eventProb p (fun w => A i w∧A j w)=q^5 := by
          change eventProb p (fun w => allPresent (triangleMask i) w∧allPresent (triangleMask j) w)=_
          rw [allPresent_and,eventProb_all_present,triangleMask_union_of_neighbors hi hN]
        rw [H,hA i hi,hA j hj]
        ring_nf; exact le_rfl) (by
          intro i hi U hU hu
          apply eventProb_disjoint_edge_families
          intro j hj
          have hne : j≠i := fun h => hu (h ▸ (mem_sdiff.mp hj).1)
          have hj' : j∈S := hU (mem_sdiff.mp hj).1
          by_cases hDis : Disjoint (triangleMask i) (triangleMask j)
          · exact hDis
          · exact ((mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hj',hne,hDis⟩)).elim)
  have hP : (∏ i∈S,(1-eventProb p (A i)))=(1-q^3)^S.card := by
    rw [show (∏ i∈S,(1-eventProb p (A i)))=(∏ _i∈S,(1-q^3)) from
      prod_congr rfl (fun i hi => by rw [hA i hi]),prod_const]
  rw [hP,hS,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

end
end JSP960.CriticalQuery.Reference
