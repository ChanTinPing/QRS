module

public import Response.ER.Atomic
@[expose] public section
open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
namespace Response.ER

def discretize (P : Law) (g : SimpleFunc UnitInterval UnitInterval) : Atomic (P.map g) := by
  classical
  let I := Set.range g
  let _ : Fintype I := g.finite_range.fintype
  let proj : UnitInterval → I := Set.rangeFactorization g
  let R := P.map proj
  have hproj : Measurable proj := g.measurable.subtype_mk
  refine ⟨I,inferInstance,fun i => R.toMeasure.real {i},Subtype.val,?_,
    (fun a => measureReal_nonneg),?_⟩
  · have hi := integral_fintype (μ := R.toMeasure) (f := fun _ => (1:ℝ)) Integrable.of_finite
    simpa using hi.symm
  intro f hf
  have hi := integral_fintype (μ := R.toMeasure) (f := fun i => f i.val) Integrable.of_finite
  simp only [smul_eq_mul] at hi
  rw [← hi,ProbabilityMeasure.toMeasure_map,integral_map g.measurable.aemeasurable
    hf.aestronglyMeasurable]
  unfold R
  rw [ProbabilityMeasure.toMeasure_map,integral_map (f := fun i : I => f i.val) hproj.aemeasurable
    (hf.comp continuous_subtypeVal).aestronglyMeasurable]
  rfl

theorem atomic_approx (P : Law) :
    ∃ Q : ℕ → Law, Tendsto Q atTop (𝓝 P) ∧ ∀ n, Nonempty (Atomic (Q n)) := by
  let g := SimpleFunc.approxOn (id : UnitInterval → UnitInterval) measurable_id univ origin
    (mem_univ _)
  have ht (x : UnitInterval) : Tendsto (fun n => g n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ origin) (x := x) (by simp)
  refine ⟨fun n => P.map (g n),?_,fun n => ⟨discretize P (g n)⟩⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (n : ℕ) : (∫ y, f y ∂(P.map (g n)).toMeasure) = ∫ x, f (g n x) ∂P.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (g n).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
  simp_rw [he]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (g n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _)
    (Eventually.of_forall fun x => f.continuous.continuousAt.tendsto.comp (ht x))

theorem atomic_negative {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (hd : 0 ≤ d) (P : Law)
    (h : phi k d P < 0) : ∃ Q : Law, Nonempty (Atomic Q) ∧ phi k d Q < 0 := by
  obtain ⟨Q,hQ,ha⟩ := atomic_approx P
  obtain ⟨n,hn⟩ := (((continuous_phi hk hd).continuousAt.tendsto.comp hQ).eventually
    (gt_mem_nhds h)).exists
  exact ⟨Q n,ha n,hn⟩
end Response.ER
