module

public import BookPrivateCavitySameMStaticTrueDegreeGatePicardLimit
public import BookPrivateCavitySameMStaticTrueDegreeGateRegularFlow
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_depth_pointwise (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (q : T) (t : ClockWindow) :
    Tendsto (fun n=>C.degGateDepth τ a n e q t) atTop (𝓝 (extendMap M e q t)) := by
  rw [Metric.tendsto_atTop] at hM ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := hM ε hε
  refine ⟨N,fun m hm=>?_⟩
  rw [Real.dist_eq,extendMap,clipTime_of_mem t.2]
  exact (pointwise_dist_le (C.degreeGateDepthMap τ a m) M t e q).trans_lt (hN m hm)

theorem degree_gate_limit_hit_bounds (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (q : T) (t : ClockWindow) :
    0≤extendMap M e q t ∧ extendMap M e q t≤t := by
  have H := degree_gate_depth_pointwise C τ a M hM e q t
  exact ⟨ge_of_tendsto H (Eventually.of_forall fun n=>(degree_gate_depth_bounds C τ a n e q t t.2).1),
    le_of_tendsto H (Eventually.of_forall fun n=>(degree_gate_depth_bounds C τ a n e q t t.2).2)⟩

theorem degree_gate_limit_step_error (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (q : T) (t : ClockWindow) (n : ℕ) :
    dist (C.degGateDepth τ a (n+1) e q t)
      (∫ x in (0:ℝ)..(t:ℝ),C.degreeGateWeighted τ a (extendMap M) e q x) ≤
      2*B*dist (C.degreeGateDepthMap τ a n) M := by
  let F := C.degreeGateWeighted τ a (C.degGateDepth τ a n) e q
  let G := C.degreeGateWeighted τ a (extendMap M) e q
  have hF : Continuous F := degree_gate_weighted_cont C τ a _ (degree_gate_depth_cont C τ a n) e q
  have hG : Continuous G := degree_gate_weighted_cont C τ a _ (continuous_extendMap M) e q
  rw [degree_gate_depth_step C τ a n e q _ t.2,Real.dist_eq,
    ←intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    ←Real.norm_eq_abs]
  have H : ‖∫ x in (0:ℝ)..(t:ℝ),F x-G x‖ ≤
      (2*B*dist (C.degreeGateDepthMap τ a n) M)*|(t:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le t.2.1] at hx
    have hxt : x∈Set.Icc 0 1 := ⟨hx.1.le,hx.2.trans t.2.2⟩
    rw [Real.norm_eq_abs]
    apply degree_gate_weighted_lipschitz C τ a _ _ _ _ _ dist_nonneg hB
    · intro y z
      have h := degree_gate_depth_bounds C τ a n y z x hxt
      exact ⟨h.1,h.2.trans hxt.2⟩
    · intro y z
      have h := degree_gate_limit_hit_bounds C τ a M hM y z ⟨x,hxt⟩
      exact ⟨h.1,h.2.trans hxt.2⟩
    · intro y z
      rw [extendMap,clipTime_of_mem hxt]
      exact pointwise_dist_le (C.degreeGateDepthMap τ a n) M ⟨x,hxt⟩ y z
  refine H.trans ?_
  rw [sub_zero,abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (by positivity) t.2.2

theorem degree_gate_limit_fixed_point (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (q : T) (t : ClockWindow) :
    extendMap M e q t=∫ x in (0:ℝ)..(t:ℝ),C.degreeGateWeighted τ a (extendMap M) e q x := by
  have hL := (degree_gate_depth_pointwise C τ a M hM e q t).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB1 : 0<2*B+1 := by positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hM (ε/(2*B+1)) (div_pos hε hB1)
  refine ⟨N,fun n hn=>?_⟩
  calc
    _ ≤ 2*B*dist (C.degreeGateDepthMap τ a n) M :=
      degree_gate_limit_step_error C τ a hB₀ hB M hM e q t n
    _ ≤ (2*B+1)*dist (C.degreeGateDepthMap τ a n) M :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (2*B+1)*(ε/(2*B+1)) := mul_lt_mul_of_pos_left (hN n hn) hB1
    _ = ε := mul_div_cancel₀ _ hB1.ne'

theorem degree_gate_limit_hit_deriv (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    [Fact (a≤1)] {B : ℝ} (hB₀ : 0≤B) (hB : ∀ e,(C.offers e).card≤B)
    (M : C(ClockWindow,(E×T)→ℝ)) (hM : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 M))
    (e : E) (q : T) (t : ℝ) (ht : t∈Set.Ioo 0 1) :
    HasDerivAt (extendMap M e q) (C.degreeGateWeighted τ a (extendMap M) e q t) t := by
  let F := C.degreeGateWeighted τ a (extendMap M) e q
  have hF : Continuous F := degree_gate_weighted_cont C τ a _ (continuous_extendMap M) e q
  have hD := integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact degree_gate_limit_fixed_point C τ a hB₀ hB M hM e q ⟨x,hx.1.le,hx.2.le⟩
end
end JSP960.BookPrivateCavity
