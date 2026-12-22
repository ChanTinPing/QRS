module

public import CriticalQueryTrueResidualForestNativeCorePlantedCostTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]

theorem forest_planted_averaged_cost_tail
    (P : FiniteLaw Ω) (G : SimpleGraph V) [DecidableRel G.Adj] (K : Ω→Finset V) (k : Ω→ℕ)
    (hk : ∀ ω,k ω≤((univ : Finset V)\K ω).card)
    (q lam nu R : ℝ) (hq : 0≤q)
    (hRates : ∀ ω,(k ω:ℝ)/(((univ : Finset V)\K ω).card:ℝ)≤q)
    (hRoot : ∀ x,pathMean P (fun ω=>if x∈K ω then (1:ℝ) else 0)≤R)
    (hlam : 0<lam) (hν : nu=q*lam) (hν₁ : nu<1) (hR : 0≤R)
    (φ f : V→ℝ) (hφ : ∀ x,1/2≤φ x∧φ x≤2)
    (hev : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x)
    (hf : ∀ x,0≤f x) (n : ℕ)
    (cost : Ω→List (Arrival (V:=V))→ℝ) (C L e : ℝ) (hC : 0≤C) (hL : 0≤L) (he : 0<e) :
    let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
    let p := fun ω=>pathLaw (trueComponentKernel G (T ω)) [] n
    pathMean P (fun ω=>probability (p ω) (fun tr=>e<rawCostSum (cost ω) (finalHistory n [] tr)))≤
      pathMean P (fun ω=>sliceMean (univ\K ω) (k ω)
        (fun X=>if forestPlantedGoodEager G (T ω) (K ω∪X) (cost ω) f C L n [] then 0 else 1))+
        ((n:ℝ)*C+L*(4*R*(∑ x : V,f x)/(1-nu)))/e := by
  classical
  let T := fun ω=>forestPlantedCursor (K ω) (k ω) (hk ω)
  let p := fun ω=>pathLaw (trueComponentKernel G (T ω)) [] n
  let B := fun ω=>sliceMean (univ\K ω) (k ω)
    (fun X=>if forestPlantedGoodEager G (T ω) (K ω∪X) (cost ω) f C L n [] then (0:ℝ) else 1)
  let d := fun ω=>pathMean (p ω) (fun w=>∑ z∈(canonicalHistory G (T ω) (finalHistory n [] w)).state.processed,f z)
  have hd : pathMean P d ≤4*R*(∑ x : V,f x)/(1-nu) :=
    forest_planted_fifo_averaged_parent_charge P G K k hk q lam nu R hq hRates hRoot hlam hν hν₁ hR φ f hφ hev hf n
  have hlin : pathMean P (fun ω=>B ω+((n:ℝ)*C+L*d ω)/e) =
      pathMean P B+((n:ℝ)*C+L*pathMean P d)/e := by
    unfold pathMean
    have h (ω : Ω) : P.mass ω*(B ω+((n:ℝ)*C+L*d ω)/e) =
        P.mass ω*B ω+((n:ℝ)*C*P.mass ω+L*(P.mass ω*d ω))/e := by ring
    simp_rw [h]
    rw [sum_add_distrib,←sum_div,sum_add_distrib,←mul_sum,←mul_sum,P.total,mul_one]
  calc
    _ ≤ pathMean P (fun ω=>B ω+((n:ℝ)*C+L*d ω)/e) := by
      unfold pathMean
      exact sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left
        (forest_planted_eager_cost_tail G (K ω) (k ω) (hk ω) (cost ω) f hf C L e hC hL he n) (P.nonneg ω)
    _ = _ := hlin
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hd hL) _) he.le) _

#print axioms forest_planted_averaged_cost_tail
end
end JSP960.CriticalQuery.FixedSample
