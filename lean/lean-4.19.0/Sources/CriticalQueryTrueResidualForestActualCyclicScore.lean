module

public import CriticalQueryTrueResidualForestActualNativeFrozenKernel
public import CriticalQueryTrueResidualForestActualPhysicalFibreTransfer
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {X V : Type*} [Fintype X] [DecidableEq X] [Fintype V] [LinearOrder V]

def nativeCyclicPhysicalLocalScore
    (G : SimpleGraph X) [DecidableRel G.Adj] (Q : Finset X→ℝ) (bad : Finset X→Prop)
    (R eH eC : ℝ) (d m : ℕ) (S : Finset X) : ℝ :=
  1296*R*(Q S)^2+
    72*(2*eH+4*eC)^2*(∑ x∈S,((rootedSampleComponent G S x).card:ℝ)^2)+
    36*R*((if bad S then 1 else 0)+(if ∃ x∈S,d≤(hostHits G x S).card then 1 else 0)+
      (if ∃ x∈S,m≤(rootedSampleComponent G S x).card then 1 else 0))

omit [Fintype X] [DecidableEq X] in
theorem native_cyclic_physical_local_score_nonneg
    (G : SimpleGraph X) [DecidableRel G.Adj] (Q : Finset X→ℝ) (bad : Finset X→Prop)
    (R eH eC : ℝ) (hR : 0≤R) (d m : ℕ) (S : Finset X) :
    0≤nativeCyclicPhysicalLocalScore G Q bad R eH eC d m S := by
  unfold nativeCyclicPhysicalLocalScore
  split <;> split <;> split <;> positivity

set_option maxHeartbeats 900000 in
omit [Fintype X] in
theorem native_cyclic_forest_local_score_bound
    (G : SimpleGraph X) [DecidableRel G.Adj] (U P J : Finset X)
    (Q : Finset X→ℝ) (bad : Finset X→Prop) (R eH eC : ℝ) (hR : 0≤R) (d m : ℕ)
    (f : ForestPhysicalRetained (V:=V) U G (fun A=>A.IsAcyclic)) :
    let F := forestCanonicalRetainedDecode U G f
    let S := J∪(univ : Finset V).image f.val
    let a := @forestCanonicalLeft V _
    let b := @forestCanonicalRight V _
    1296*R*(Q ((P∪J)∪(univ : Finset V).image f.val))^2+
      72*(2*eH+4*eC)^2*forestActualCubicMass a b F.val+
      36*R*(if bad ((P∪J)∪(univ : Finset V).image f.val) ∨
        (∃ x,(forestGraphicGraph a b F.val).degree x>d) ∨
        (∃ x,m<(forestComponentVertices ((forestGraphicGraph a b F.val).connectedComponentMk x)).card)
        then 1 else 0) ≤
    nativeCyclicPhysicalLocalScore G (fun S=>Q (P∪S)) (fun S=>bad (P∪S)) R eH eC d m S := by
  classical
  intro F S a b
  have hS : (univ : Finset V).image f.val⊆S := subset_union_right
  unfold nativeCyclicPhysicalLocalScore
  have hJ : (P∪J)∪(univ : Finset V).image f.val=P∪S := union_assoc _ _ _
  rw [hJ]
  apply add_le_add (add_le_add le_rfl ?_) ?_
  · apply mul_le_mul_of_nonneg_left (forest_canonical_cubic_monotone_source G U S f hS)
    positivity
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hBad : bad (P∪S)
    · rw [ite_eq_left hBad,ite_eq_left (Or.inl hBad)]
      split <;> split <;> norm_num
    · by_cases hD : ∃ x∈S,d≤(hostHits G x S).card
      · rw [ite_eq_right hBad,ite_eq_left hD]
        split <;> split <;> norm_num
      · by_cases hC : ∃ x∈S,m≤(rootedSampleComponent G S x).card
        · rw [ite_eq_right hBad,ite_eq_right hD,ite_eq_left hC]
          split <;> norm_num
        · have hd : ∀ x∈S,(hostHits G x S).card≤d := by
            intro x hx
            exact (Nat.lt_of_not_ge (fun h=>hD ⟨x,hx,h⟩)).le
          have hm : ∀ x∈S,(rootedSampleComponent G S x).card≤m := by
            intro x hx
            exact (Nat.lt_of_not_ge (fun h=>hC ⟨x,hx,h⟩)).le
          have hd' : ¬∃ x,(forestGraphicGraph a b F.val).degree x>d := by
            rintro ⟨x,hx⟩
            exact (not_lt_of_ge (forest_canonical_degree_cap_source G U S f hS d hd x)) hx
          have hm' : ¬∃ x,m<(forestComponentVertices
              ((forestGraphicGraph a b F.val).connectedComponentMk x)).card := by
            rintro ⟨x,hx⟩
            exact (not_lt_of_ge (forest_canonical_component_cap_source G U S f hS m hm x)) hx
          simp [hBad,hD,hC,hd',hm']

#print axioms native_cyclic_forest_local_score_bound
end
end JSP960.CriticalQuery.FixedSample
