module

public import CriticalQueryTrueResidualForestActualCyclicScore
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

set_option maxHeartbeats 800000 in
theorem native_cyclic_physical_local_score_mean
    (G : SimpleGraph X) [DecidableRel G.Adj] (Q : Finset X→ℝ) (bad : Finset X→Prop)
    (R eH eC : ℝ) (d m : ℕ) (P : FiniteLaw (Finset X)) :
    pathMean P (nativeCyclicPhysicalLocalScore G Q bad R eH eC d m) =
      1296*pathMean P (fun S=>R*(Q S)^2)+
      72*(2*eH+4*eC)^2*pathMean P
        (fun S=>∑ x∈S,((rootedSampleComponent G S x).card:ℝ)^2)+
      36*(pathMean P (fun S=>R*(if bad S then 1 else 0))+
        pathMean P (fun S=>R*(if ∃ x∈S,d≤(hostHits G x S).card then 1 else 0))+
        pathMean P (fun S=>R*(if ∃ x∈S,m≤(rootedSampleComponent G S x).card then 1 else 0))) := by
  unfold pathMean nativeCyclicPhysicalLocalScore
  simp only [mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

#print axioms native_cyclic_physical_local_score_mean
end
end JSP960.CriticalQuery.FixedSample
