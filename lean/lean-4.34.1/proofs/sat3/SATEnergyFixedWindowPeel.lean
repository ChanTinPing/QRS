module

public import SATEnergyFixedWindowDraw
@[expose] public section

/-! Evaluate the same ordered-window law by finite Probe averages over
physical addresses. Multiple addresses encoding one mark add their
weights; no assumption that the map is injective. An independent finite
clock bank can be attached without any factor depending on the bank size. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset
namespace Response.SATModel.EnergyBridge.WindowTrace
attribute [local instance] listSpace listSingle

variable {X S I : Type} [Countable X] [Fintype I]

omit [Countable X] in
theorem draw_split (μ : Probe.Law I) (f : I → AtWordPort X)
    (g : AtWordPort X → ℝ≥0∞) :
    (∑' y, draw μ f {y} * g y) = ∑ i, ENNReal.ofReal (μ.w i) * g (f i) := by
  simp only [draw,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => (CompleteLattice.summable (α := ℝ≥0∞)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (f i)]
  · simp only [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator_of_mem
      (Set.mem_singleton _),mul_one,Pi.one_apply]
  · intro y hy
    simp [Measure.dirac_apply' _ (measurableSet_singleton _),Set.indicator,Ne.symm hy]

theorem one_draw (K : S → Measure (AtWordPort X)) (next : S → AtWordPort X → S)
    (hK : ∀ s, IsProbabilityMeasure (K s)) (k : ℕ) (s : S)
    (μ : Probe.Law I) (f : I → AtWordPort X) (h : K s = draw μ f)
    (E : Set (List (AtWordPort X))) :
    (law K next (k+1) s).real E =
      Probe.avg μ (fun i => (law K next k (next s (f i))).real (List.cons (f i) ⁻¹' E)) := by
  have hE : MeasurableSet E := trivial
  have hs (y : AtWordPort X) :
      (K s {y} • Measure.map (List.cons y) (law K next k (next s y))) E =
      draw μ f {y} * law K next k (next s y) (List.cons y ⁻¹' E) := by
    rw [_root_.smul_apply,smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hE,h]
  rw [Measure.real,law,Measure.sum_apply _ hE]
  simp_rw [hs]
  rw [draw_split μ f (fun y => law K next k (next s y) (List.cons y ⁻¹' E))]
  rw [ENNReal.toReal_sum (fun i _ => by
    let _ := probability K next hK k (next s (f i))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (μ.nonneg i)]; rfl

theorem bank_bound {Y : Type} [MeasurableSpace Y] {ε : ℝ} (P Q : Measure Y)
    (tv : ∀ E : Set Y, |P.real E - Q.real E| < ε)
    (μ : Probe.Law I) (read : I → Set Y) :
    Probe.avg μ (fun i => P.real (read i)) ≤ Probe.avg μ (fun i => Q.real (read i)) + ε := by
  calc
    _ ≤ Probe.avg μ (fun i => Q.real (read i) + ε) :=
      Probe.mono _ (fun i => by
        have h := (abs_lt.mp (tv (read i))).2
        linarith)
    _ = _ := by rw [Probe.add, Probe.avg_const]

#print axioms one_draw
#print axioms bank_bound
end Response.SATModel.EnergyBridge.WindowTrace
