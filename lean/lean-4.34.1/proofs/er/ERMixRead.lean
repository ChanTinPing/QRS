module

public import ERMixEdgeBill
public import ERChartEdgeAnchor
public import ERMixedTransfer
public import ERMixStar
@[expose] public section

/-! Reconstruct the compact price and the actual scalar potential
from the same finite experiment. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

open MeasureTheory Chart
variable {k : ℕ} (hk : 2 ≤ k) (G : Grid k) (d : ℝ)

theorem read_pair (F : C(Chart.T k × Chart.T k,ℝ)) :
    (∫ z, F z ∂G.law.toMeasure.prod G.law.toMeasure) =
      pair G (fun x y => F (G.point x,G.point y)) := by
  rw [integral_prod _ (F.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  let f (x : Chart.T k) : C(Chart.T k,ℝ) := ⟨fun y => F (x,y),
    F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have c : Continuous fun x => avg G.joint (fun z => f x (G.point z)) :=
    continuous_finsetSum _ fun z _ => continuous_const.mul
      (F.continuous.comp (continuous_id.prodMk continuous_const))
  refine Eq.trans ?_ (G.read ⟨_,c⟩)
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => G.read (f x))

include hk in
theorem bare_q (x y : G.D × G.X) :
    1-bareDot G x y = q k (G.base x.1) (G.base y.1) := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  unfold bareDot p Grid.bare q
  field_simp

theorem value_eq : value hk d G.law =
    E G d (fun s => entropyMass (T hk G s)) - d/2 * edgeCost G := by
  rw [value,E_star,compactEdgeMixed,read_pair]
  simp only [kernel_read,edgeCost,bare_q hk]
  rfl

include hk in
theorem base_eq : (∫ z, Real.log (q k z.1 z.2) ∂(priorLaw G.law).toMeasure.prod
    (priorLaw G.law).toMeasure) = -edgeBase G := by
  have c : Continuous (fun z : UnitInterval × UnitInterval => Real.log (q k z.1 z.2)) :=
    (show Continuous (fun z : UnitInterval × UnitInterval => q k z.1 z.2) by
      unfold q; fun_prop).log (fun z => (q_pos hk z.1 z.2).ne')
  let f : Chart.T k × Chart.T k → UnitInterval × UnitInterval := Prod.map Prod.fst Prod.fst
  have cf : Continuous f := continuous_fst.prodMap continuous_fst
  rw [priorLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ measurable_fst measurable_fst,
    integral_map_of_stronglyMeasurable cf.measurable c.stronglyMeasurable]
  refine (read_pair G ⟨_,c.comp cf⟩).trans ?_
  simp only [edgeBase,bare_q hk,pair,avg,mul_neg,sum_neg_distrib,neg_neg]
  rfl

theorem C_eq (n : ℕ) :
    (∫ s, Real.log (ER.Z k (inputs s)) ∂listLaw (priorLaw G.law) n) =
    -avg (Probe.iid G.joint (Fin n)) (fun y => -Real.log (Z₀ hk G ⟨n,y⟩)) := by
  have h : (Chart.iid G.law n).map scalars = listLaw (priorLaw G.law) n :=
    Measure.pi_map_pi (μ := fun _ : Fin n => G.law.toMeasure) (f := fun _ => Prod.fst)
      fun _ => measurable_fst.aemeasurable
  have c := (continuous_Z hk n).log (fun s => (z_pos hk s).ne')
  rw [←h,integral_map_of_stronglyMeasurable scalars_cont.measurable c.stronglyMeasurable]
  refine (G.iid_read n ⟨_,c.comp scalars_cont⟩).trans ?_
  simp only [avg,mul_neg,sum_neg_distrib,neg_neg]
  refine sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  change Real.log (ER.Z k (inputs (scalars (G.point ∘ y)))) = _
  rw [←prior_z hk,G.word_eq]
  rfl

theorem phi_eq : phi k d (priorLaw G.law) = d/2 * edgeBase G - C hk G d := by
  simp only [phi,C_eq hk,base_eq hk,C,E,mul_neg,tsum_neg]
  ring

#print axioms phi_eq
#print axioms value_eq
end Response.ERLower.Mixed
