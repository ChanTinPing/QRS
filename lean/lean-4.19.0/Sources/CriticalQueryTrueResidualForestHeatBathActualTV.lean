module

public import CriticalQueryTrueResidualForestHeatBathActualHit
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {E V Ω β : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype Ω] [Fintype β] [DecidableEq β]

def forestActualEditFootprint (a b : E→V) (p : ℝ) (S T : Finset E) : ℝ :=
  ∑ C,forestActualHit a b p S T C*forestActualComponentSize a b S C

def forestActualCubicMass (a b : E→V) (S : Finset E) : ℝ :=
  ∑ C,(forestActualComponentSize a b S C)^3

/-- The explicit remainder cost for the true forest distribution. The
actual switch can affect at most two pre-move components. Each component
is struck at rate no greater than (p*|V|+1-p) times its size. -/
theorem forest_graphic_actual_footprint_eventTV
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i)))
    (hNe : ∀ i,a i≠b i) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (P : FiniteLaw Ω) (F : Ω→FeasibleEdgeState E (forestGraphicFeasible a b))
    (X : FeasibleEdgeState E (forestGraphicFeasible a b) →
      FeasibleEdgeState E (forestGraphicFeasible a b) → Ω → β)
    (m : ℕ) (hm : ∀ ω,(F ω).val.card≤m)
    (good : Ω→FeasibleEdgeState E (forestGraphicFeasible a b)→Prop) [DecidableRel good]
    (density : Ω→ℝ) (L : ℝ)
    (hGood : ∀ ω y,good ω y →
      forestExteriorClippedLog P F X
        (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1)
          (F ω) y (X (F ω) y ω)≤(density ω+L*forestActualEditFootprint a b p (F ω).val y.val)^2) :
    EventTVBound (mapLaw P F).mass
      (edgeProductConditionedLaw (forestGraphicFeasible a b) (forest_graphic_empty a b) p hp hp1).mass
      (√((4/(1-p))*(2*(p*(Fintype.card E:ℝ)+(1-p)*m)*mean P (fun ω=>(density ω)^2)+
        4*L^2*(p*(Fintype.card V:ℝ)+1-p)*mean P (fun ω=>forestActualCubicMass a b (F ω).val)+
        mean P (fun ω=>∑ y,edgeHeatBathRate p (F ω).val y.val*(if good ω y then 0 else 1))))) := by
  let hit := fun ω (y : FeasibleEdgeState E (forestGraphicFeasible a b)) C=>
    forestActualHit a b p (F ω).val y.val C
  let sz := fun ω C=>forestActualComponentSize a b (F ω).val C
  have hRate (ω : Ω) :
      (∑ y : FeasibleEdgeState E (forestGraphicFeasible a b),edgeHeatBathRate p (F ω).val y.val)≤
          p*(Fintype.card E:ℝ)+(1-p)*m := by
    refine (forest_heatbath_total_rate _ p hp.le hp1.le (F ω)).trans ?_
    have h : ((F ω).val.card:ℝ)≤m := by exact_mod_cast hm ω
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp1.le)]
  have hSz (ω : Ω) C : 0≤sz ω C := by
    unfold sz forestActualComponentSize
    split <;> positivity
  have h := forest_graphic_physical_eventTV a b hI hNe p hp hp1 P F X
    (p*(Fintype.card E:ℝ)+(1-p)*m) L 2 (p*(Fintype.card V:ℝ)+1-p) (by norm_num)
    good density (fun ω y=>forestActualEditFootprint a b p (F ω).val y.val) hit sz hRate
    (fun ω y c=>forest_actual_hit_nonneg a b p (F ω).val y.val c)
    (fun ω y=>sum_nonneg fun C _=>mul_nonneg (forest_actual_hit_nonneg a b p (F ω).val y.val C) (hSz ω C))
    (fun ω y=>forest_actual_hit_sum a b p (F ω).val y.val)
    (fun _ _=>le_rfl)
    (fun ω C=>forest_actual_hit_load a b hI hNe p hp.le hp1.le (F ω) C)
    hGood
  convert h using 3
  unfold forestActualCubicMass sz
  ring

end
end JSP960.CriticalQuery.Predictable

