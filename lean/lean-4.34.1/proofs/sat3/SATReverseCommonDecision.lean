module

public import SATReverseClauseRowProjection
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER

variable {d : ℕ} {Γ : SignedReports d}

theorem CountableBayes.has_full (h : CountableBayes d Γ) :
    ∃ E : FullReader Γ,∀ s,PortBayes Γ s (E.F s) := by
  choose f hm hr hb using h.read
  exact ⟨⟨f,hm,hr⟩,hb⟩

theorem screen_finite (h : CountableFixed d Γ) (E : FullReader Γ)
    {w : Letter d → ℝ≥0∞} {u : ℝ≥0∞} (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u) :
    IsFiniteMeasure (screenSum (h.reply true) w) := by
  rw [screenSum_image h E w]
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  refine ENNReal.sum_lt_top.mpr fun i _=>?_
  let _ := row_finite h.bary true (fun _ : Fin 3=>false) i hu hw
  exact measure_lt_top _ _

theorem screen_integral (h : CountableFixed d Γ) (E : FullReader Γ)
    {w : Letter d → ℝ≥0∞} {u : ℝ≥0∞} (hu : u ≠ ∞) (hw : ∀ j,w j ≤ u)
    {g : Output d → ℝ} (hg : Measurable g) {c : ℝ} (hB : ∀ q, |g q| ≤ c) :
    (∫ q,g q ∂screenSum (h.reply true) w) =
      ∑ i : Fin 3,∫ x,g (E.F true 3 (fun _=>false) i x) ∂row Γ true (fun _=>false) i w := by
  let _ := screen_finite h E hu hw
  have hi : Integrable g (screenSum (h.reply true) w) := Integrable.of_bound
    hg.aestronglyMeasurable c (.of_forall fun q=>by rw [Real.norm_eq_abs];exact hB q)
  rw [screenSum_image h E w] at hi ⊢
  rw [integral_sum_measure hi,tsum_fintype]
  exact Finset.sum_congr rfl fun i _=>integral_map (E.meas _ _ _ _).aemeasurable hg.aestronglyMeasurable

theorem objective_screen (h : CountableFixed d Γ) (E : FullReader Γ)
    {w v : Letter d → ℝ≥0∞} {u : ℝ≥0∞} (hu : u ≠ ∞)
    (hw : ∀ j,w j ≤ u) (hv : ∀ j,v j ≤ w j) (k : ℕ)
    {a : Output d → UnitInterval} (ha : Measurable a) :
    objective k (screenSum (h.reply true) w) (screenSum (h.reply true) v) a =
    ∑ i : Fin 3,objective k (row Γ true (fun _=>false) i w) (row Γ true (fun _=>false) i v)
      (a ∘ E.F true 3 (fun _=>false) i) := by
  have hg (p : ℝ) : Measurable (fun q=>gain k p (a q).val) :=
    (gain_cont k).measurable.comp (measurable_const.prodMk ha.subtypeVal)
  have h₀ (q : Output d) := gain_bound k (p:=0) ⟨le_rfl,zero_le_one⟩ (a q).property
  have h₁ (q : Output d) := gain_bound k (p:=1) ⟨zero_le_one,le_rfl⟩ (a q).property
  have he (q : Output d) : |gain k 1 (a q).val-gain k 0 (a q).val| ≤ ((k:ℝ)+1)+((k:ℝ)+1) :=
    (abs_sub _ _).trans (add_le_add (h₁ q) (h₀ q))
  unfold objective
  rw [screen_integral h E hu hw (hg 0) h₀,screen_integral h E hu
    (fun j=>(hv j).trans (hw j)) (g:=fun q=>gain k 1 (a q).val-gain k 0 (a q).val)
    ((hg 1).sub (hg 0)) he,Finset.sum_add_distrib]
  rfl

#print axioms objective_screen
end Response.SATModel.ReverseReport.Cavity
