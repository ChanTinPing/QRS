module

public import CriticalQueryTrueResidualForestNativeCorePlantedCostExact
public import CriticalQueryTrueResidualForestNativeCorePlantedReachTail
public import CriticalQueryReferenceKernelAssembly
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

theorem forest_planted_packet_count_tape_tv
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (W n : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (L C A e : ℝ) (hL : 0<L) (hC : 0≤C) (hA : 0≤A) (he : 0<e)
    (hGood : ∀ ω X, X∈((univ:Finset V)\K ω).powersetCard (k ω) →
      ((forestPlantedReachSet G (K ω∪X) (K ω)).card:ℝ)≤L →
      let T := forestPlantedCursor (K ω) (k ω) (hk ω)
      forestPlantedGoodEager G T (K ω∪X) (forestPlantedTrueCountCost G T W μ hμ) f C A n []) :
    let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
    let out := fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W
    let Q := fun ω=>mapLaw (pathLaw (actualJointView (trueComponentKernel G (T ω)) out) [] n)
      (mapPath Prod.fst n)
    let Z := fun ω=>pathLaw (forestPlantedVisibleKernel (active (T ω).state.queue).length W μ hμ) [] n
    EventTVBound (referenceJointMass P Q) (referenceJointMass P Z)
      ((4*R*(Fintype.card V:ℝ)/(1-nu))/L+
        ((n:ℝ)*C+A*(4*R*(∑ x : V,f x)/(1-nu)))/e+√e) := by
  classical
  dsimp only
  let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
  let out := fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount (V:=V) W
  let cost := fun ω=>forestPlantedTrueCountCost G (T ω) W μ hμ
  let p := fun ω=>pathLaw (trueComponentKernel G (T ω)) [] n
  let Q := fun ω=>mapLaw (pathLaw (actualJointView (trueComponentKernel G (T ω)) out) [] n)
    (mapPath Prod.fst n)
  let Z := fun ω=>pathLaw (forestPlantedVisibleKernel (active (T ω).state.queue).length W μ hμ) [] n
  let δ := fun ω=>probability (p ω) (fun tr=>e<rawCostSum (cost ω) (finalHistory n [] tr))
  have hTV (ω : Ω) : EventTVBound (Q ω).mass (Z ω).mass (δ ω+√e) :=
    forest_planted_actual_cost_tv G (T ω) W μ hμ n e he.le
  have hJ := reference_joint_kernel_tv P P Q Z 0 (fun ω=>δ ω+√e)
    (fun S=>by rw [sub_self,abs_zero]) hTV
  have hCost := forest_planted_averaged_cost_tail P G K k hk q lam nu R hq hRates hRoot
    hlam hν hν₁ hR φ f hφ hev hf n cost C A e hC hA he
  have hTail := forest_planted_averaged_reach_size_tail P G K k hk q lam nu R hq hRates hRoot
    hlam hν hν₁ hR φ hφ hev L hL
  have hBad : pathMean P (fun ω=>sliceMean (univ\K ω) (k ω)
      (fun X=>if forestPlantedGoodEager G (T ω) (K ω∪X) (cost ω) f C A n [] then (0:ℝ) else 1))≤
      (4*R*(Fintype.card V:ℝ)/(1-nu))/L := by
    refine le_trans ?_ hTail
    unfold pathMean
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
    unfold sliceMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro X hX
    by_cases hX' : L<((forestPlantedReachSet G (K ω∪X) (K ω)).card:ℝ)
    · rw [ite_eq_left hX']
      split <;> norm_num
    · rw [ite_eq_right hX',ite_eq_left (hGood ω X hX (le_of_not_gt hX'))]
  have hMean : mean P (fun ω=>δ ω+√e)=pathMean P δ+√e := by
    unfold mean pathMean
    simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul]
  rw [zero_add,hMean] at hJ
  change EventTVBound (referenceJointMass P Q) (referenceJointMass P Z) _
  intro S
  exact (hJ S).trans (add_le_add_left (hCost.trans (add_le_add_left hBad _)) _)

#print axioms forest_planted_packet_count_tape_tv
end
end JSP960.CriticalQuery.FixedSample
