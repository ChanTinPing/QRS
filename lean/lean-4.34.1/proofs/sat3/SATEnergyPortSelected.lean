module

public import SATEnergyShiftedRead
public import SATEnergyPortHead
public import SATEnergyCountableFixed
public import SATEnergyRedrawPortAvg
@[expose] public section

/-! Finite selection of matching rows. A word may occur many times;
rows are grouped before normalising the missing-letter posterior. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport.PortHead
variable {A X J W D : Type} [Fintype A] [Fintype X] [Fintype W] [Fintype D]

theorem marginal_dom (e : W → A) (a : W → ℝ≥0) (t : ℝ) (ht : 0 ≤ t)
    (μ : Probe.Law X) (r : X → A) (L : X → ℝ) (hl : ∀ x, 0 ≤ L x)
    (pick : W → X → Prop) [∀ w, DecidablePred (pick w)]
    (hu : ∀ x w z, pick w x → pick z x → w=z)
    (he : ∀ x w, pick w x → e w = r x)
    (hc : ∀ w, (a w : ℝ) = t * avg μ (fun x => if pick w x then L x else 0))
    (i : A) : headMarginal e a i ≤ t * marginal μ r L i := by
  have h (w : W) :
      (if e w=i then (a w : ℝ) else 0) = t * avg μ
        (fun x => if pick w x ∧ e w=i then L x else 0) := by
    rw [hc]
    by_cases hwi : e w = i
    · simp [hwi]
    · simp [hwi,avg]
  unfold headMarginal marginal
  simp_rw [h]
  rw [← mul_sum,← SATGraph.avg_sum]
  refine mul_le_mul_of_nonneg_left (Probe.mono μ fun x => ?_) ht
  by_cases hx : ∃ w, pick w x ∧ e w=i
  · obtain ⟨w,hw⟩ := hx
    rw [sum_eq_single w,ite_eq_left hw]
    · have hir : r x = i := (he x w hw.1).symm.trans hw.2
      simp [atom,hir]
    · exact fun z _ hz => ite_eq_right (fun hg => hz (hu x z w hg.1 hw.1))
    · simp
  · rw [sum_eq_zero (fun w _ => ite_eq_right (not_exists.mp hx w))]
    exact mul_nonneg (hl x) ((atom _).nonneg _)

theorem selected [Nonempty A] (f : UnitTest A) (u : A → Option J)
    (g : CompactPosterior J →ᵇ ℝ) (hf : ∀ q : SimplexRow A, 3 + f.val q.val = g (cutRow u q))
    (out : W → J) (e : W → A) (hu : ∀ w, u (e w) = some (out w))
    (a : W → ℝ≥0) (t : ℝ) (ht : 0 ≤ t)
    (μ : Probe.Law X) (r : X → A) (L : X → ℝ) (hl : ∀ x, 0 ≤ L x)
    (pick : W → X → Prop) [∀ w, DecidablePred (pick w)]
    (hp : ∀ x w z, pick w x → pick z x → w=z)
    (he : ∀ x w, pick w x → e w = r x)
    (hc : ∀ w, (a w : ℝ) = t * avg μ (fun x => if pick w x then L x else 0)) :
    finiteLikelihoodWeightedReport out g a ≤ t * (3 * avg μ L + f.project μ r L) := by
  rw [← shifted_head f u g hf out e a hu,← shifted_marginal]
  exact shiftedRead_mono f (headMarginal_nn _ _) (marginal_dom e a t ht μ r L hl pick hp he hc)

variable {n : ℕ} [Countable J]

private theorem fst_ok {E L : Type} [MeasurableSpace E] [MeasurableSpace L] (μ : Measure E)
    (ν : Measure L) [IsProbabilityMeasure ν] : MeasurePreserving Prod.fst (μ.prod ν) μ :=
  measurePreserving_fst

theorem punctured_map (u : A → Option J) (i : Fin n) (v : ProbabilityMeasure (SimplexRow A)) :
    MeasurePreserving (fun q : Fin n → SimplexRow A => fun k : OtherSlots i => cutRow u (q k.val))
      (Measure.pi fun _ => (v : Measure _))
      (Measure.pi fun _ => (cutLaw u v : Measure _)) := by
  have hp : MeasurePreserving (fun q : Fin n → SimplexRow A => fun k : OtherSlots i => q k.val)
      (Measure.pi fun _ => (v : Measure _)) (Measure.pi fun _ => (v : Measure _)) :=
    (fst_ok (μ:=Measure.pi fun _ : OtherSlots i => (v : Measure (SimplexRow A)))
      (ν:=Measure.pi fun _ : {k : Fin n // ¬ k ≠ i} => (v : Measure (SimplexRow A)))).comp
      (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n => SimplexRow A)
        (fun _ : Fin n => (v : Measure (SimplexRow A))) (fun k => k ≠ i))
  have hcut : MeasurePreserving (fun q : OtherSlots i → SimplexRow A => fun k => cutRow u (q k))
      (Measure.pi fun _ => (v : Measure _)) (Measure.pi fun _ => (cutLaw u v : Measure _)) :=
    ⟨Measurable.of_eval (fun k => (cutRow_continuous u).measurable.comp (measurable_pi_apply k)),
      Measure.pi_map_pi (fun _ => (cutRow_continuous u).measurable.aemeasurable)⟩
  exact hcut.comp hp

#print axioms selected
#print axioms punctured_map
end Response.SATModel.ReverseReport.PortHead
