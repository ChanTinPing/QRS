module

public import CriticalQueryTrueResidualForestNativeCorePlantedQuota
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

theorem forest_planted_averaged_reach_size_tail
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (L : ℝ) (hL : 0<L) :
    pathMean P (fun ω=>sliceMean (univ\K ω) (k ω)
      (fun S=>if L<(forestPlantedReachSet G (K ω∪S) (K ω)).card then (1:ℝ) else 0))≤
      (4*R*(Fintype.card V:ℝ)/(1-nu))/L := by
  have hA := forest_seeded_averaged_occupation P G K k hk q lam nu R hq hRates hRoot
    hlam hν hν₁ hR φ (fun _=>1) hφ hev (fun _=>zero_le_one)
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at hA
  have hEq (ω : Ω) (S : Finset V) :
      (forestPlantedReachSet G (K ω∪S) (K ω)).card =
        ∑ z : V,if forestSeedReachable G (K ω∪S) (K ω) z then (1:ℝ) else 0 := by
    rw [←sum_filter]
    simp [forestPlantedReachSet]
  simp_rw [←hEq] at hA
  apply (le_div_iff₀ hL).mpr
  apply le_trans _ hA
  unfold pathMean
  rw [sum_mul]
  apply sum_le_sum
  intro ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
  unfold sliceMean
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro S _
  split
  · rename_i hh
    simpa only [one_mul] using hh.le
  · simp

#print axioms forest_planted_averaged_reach_size_tail
end
end JSP960.CriticalQuery.FixedSample
