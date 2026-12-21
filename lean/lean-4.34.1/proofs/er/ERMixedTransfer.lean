module

public import ERGridApprox
public import ERChartRepair
@[expose] public section

/-! The mixed-channel obstruction only has to be proved on finite
calibrated experiments. Both endpoint regions are closed. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Filter Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

def priorLaw (μ : ProbabilityMeasure (T k)) : ER.Law :=
  μ.map Prod.fst

theorem prior_read (μ : ProbabilityMeasure (T k)) (f : C(UnitInterval,ℝ)) :
    (∫ s, f s ∂(priorLaw μ).toMeasure) = ∫ t, f t.1 ∂μ.toMeasure := by
  rw [priorLaw,ProbabilityMeasure.toMeasure_map]
  exact integral_map_of_stronglyMeasurable (show Measurable (Prod.fst : T k → UnitInterval) from measurable_fst) f.continuous.stronglyMeasurable

theorem prior_limit {P : ER.Law} {μ : ProbabilityMeasure (T k)}
    (h : Balanced P μ) {G : ℕ → Grid k} (lim : Tendsto (fun i => (G i).law) atTop (𝓝 μ)) :
    Tendsto (fun i => priorLaw (G i).law) atTop (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C(UnitInterval,ℝ) := f.toContinuousMap
  change Tendsto (fun i => ∫ s, g s ∂(priorLaw (G i).law).toMeasure) _ (𝓝 (∫ s, g s ∂P.toMeasure))
  simp_rw [prior_read,← h.1 g]
  exact (read_cont (g.continuous.comp continuous_fst)).continuousAt.tendsto.comp lim

theorem second_cont (a : Fin k) : Continuous (fun μ : ProbabilityMeasure (T k) =>
    (k:ℝ) * ∫ t, (t.2.val a)^2 ∂μ.toMeasure) :=
  continuous_const.mul (read_cont (((col k).P a).continuous.pow 2))

theorem low_closed : IsClosed {μ : ProbabilityMeasure (T k) | Low μ} := by
  simp only [Low,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le (second_cont a) continuous_const

theorem high_closed : IsClosed {μ : ProbabilityMeasure (T k) | High μ} := by
  simp only [High,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le continuous_const (second_cont a)

def MixedGridSign (d : ℝ) :=
  ∀ G : Grid k, avg G.u (fun j => (G.base j).val) ≤ 1/((k:ℝ)-1) →
    0 < phi k d (priorLaw G.law) → ¬Low G.law → ¬High G.law → value hk d G.law ≤ 0

include hd in
theorem mixed_transfer (bound : MixedGridSign hk d) {P : ER.Law} {μ : ProbabilityMeasure (T k)}
    (h : Balanced P μ) (small : wild P ≤ 1/((k:ℝ)-1)) (pos : 0 < phi k d P)
    (lo : ¬Low μ) (hi : ¬High μ) : value hk d μ ≤ 0 := by
  obtain ⟨G,mean,lim⟩ := approximate h
  have pl := ((continuous_phi hk hd.le).tendsto _).comp (prior_limit h lim)
  refine le_of_tendsto (((value_cont hk hd).tendsto _).comp lim) ?_
  filter_upwards [pl.eventually (lt_mem_nhds pos),
    lim.eventually (low_closed.isOpen_compl.eventually_mem lo),
    lim.eventually (high_closed.isOpen_compl.eventually_mem hi)] with i p a b
  exact bound _ ((mean i).le.trans small) p a b

#print axioms mixed_transfer
end Response.ERLower.Chart
