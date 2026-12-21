module

public import BookPrivateCavityDepth
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory intervalIntegral Set Filter
open scoped BigOperators Topology

variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

abbrev ClockWindow := Icc (0 : ℝ) 1

noncomputable def Catalog.depthMap (C : Catalog (E := E) (T := T)) (m : ℕ) :
    C(ClockWindow, (E × T) → ℝ) where
  toFun := fun t i => C.depthHit m i.1 i.2 t
  continuous_toFun := continuous_pi fun i => (depthHit_continuous C m i.1 i.2).comp continuous_subtypeVal

noncomputable def clipTime (t : ℝ) : ClockWindow :=
  ⟨max 0 (min t 1), le_max_left .., max_le (by norm_num) (min_le_right ..)⟩

theorem continuous_clipTime : Continuous clipTime :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clipTime_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    clipTime t = ⟨t, ht⟩ := by
  apply Subtype.ext
  simp [clipTime, min_eq_left ht.2, max_eq_right ht.1]

noncomputable def extendMap (M : C(ClockWindow, (E × T) → ℝ))
    (e : E) (a : T) (s : ℝ) : ℝ := M (clipTime s) (e,a)

omit [DecidableEq T] [Fintype E] [Fintype T] in
theorem continuous_extendMap (M : C(ClockWindow, (E × T) → ℝ)) (e : E) (a : T) :
    Continuous (extendMap M e a) :=
  (continuous_apply (e,a)).comp (M.continuous.comp continuous_clipTime)

theorem depthMap_dist_le (C : Catalog (E := E) (T := T)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) (n : ℕ) :
    dist (C.depthMap n) (C.depthMap (n+1)) ≤ (2*B)^n / (Nat.factorial (n+1) : ℝ) := by
  let d : ℝ := (2*B)^n / (Nat.factorial (n+1) : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  rw [dist_comm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ hd).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg hd).mpr
  intro i
  change |C.depthHit (n+1) i.1 i.2 x - C.depthHit n i.1 i.2 x| ≤ d
  refine (successive_depthHit_le C hB₀ hB n i.1 i.2 x x.2).trans ?_
  have hx : (x : ℝ) ^ (n+1) ≤ 1 := pow_le_one₀ x.2.1 x.2.2
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hx) (Nat.cast_nonneg _)

theorem summable_depthBound {B : ℝ} (hB₀ : 0 ≤ B) :
    Summable (fun n : ℕ => (2*B)^n / (Nat.factorial (n+1) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_pow_div_factorial (2*B))
  apply div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos n))
  exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ n))

theorem depthMap_exists_limit (C : Catalog (E := E) (T := T)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) :
    ∃ M : C(ClockWindow, (E × T) → ℝ), Tendsto (C.depthMap) atTop (𝓝 M) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (depthMap_dist_le C hB₀ hB) (summable_depthBound hB₀))

omit [DecidableEq T] in
theorem pointwise_dist_le (M N : C(ClockWindow, (E × T) → ℝ))
    (t : ClockWindow) (e : E) (a : T) :
    |M t (e,a) - N t (e,a)| ≤ dist M N := by
  rw [dist_eq_norm]
  change ‖(M - N) t (e,a)‖ ≤ ‖M - N‖
  exact (norm_le_pi_norm ((M - N) t) (e,a)).trans (ContinuousMap.norm_coe_le_norm _ _)

theorem extendMap_is_limit (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Tendsto C.depthMap atTop (𝓝 M))
    (e : E) (a : T) (t : ClockWindow) :
    Tendsto (fun n => C.depthHit n e a t) atTop (𝓝 (extendMap M e a t)) := by
  rw [Metric.tendsto_atTop] at hM ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hM ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, extendMap, clipTime_of_mem t.2]
  exact (pointwise_dist_le (C.depthMap m) M t e a).trans_lt (hN m hm)

theorem limitHit_bounds (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Tendsto C.depthMap atTop (𝓝 M))
    (t : ClockWindow) (e : E) (a : T) : 0 ≤ extendMap M e a t ∧ extendMap M e a t ≤ t := by
  have h := extendMap_is_limit C M hM e a t
  exact ⟨ge_of_tendsto h (Eventually.of_forall fun n => (depthHit_bounds C n e a t t.2).1),
    le_of_tendsto h (Eventually.of_forall fun n => (depthHit_bounds C n e a t t.2).2)⟩


theorem limitUpdate_dist_le (C : Catalog (E := E) (T := T)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) (M : C(ClockWindow, (E × T) → ℝ))
    (hM : Tendsto C.depthMap atTop (𝓝 M)) (e : E) (a : T) (t : ClockWindow) (n : ℕ) :
    dist (C.depthHit (n+1) e a t)
      (∫ x in (0 : ℝ)..(t : ℝ), C.omit (extendMap M) (C.left e a) a x *
        C.omit (extendMap M) (C.right e a) a x) ≤ 2 * B * dist (C.depthMap n) M := by
  let ff (x : ℝ) := C.omit (C.depthHit n) (C.left e a) a x *
    C.omit (C.depthHit n) (C.right e a) a x
  let gg (x : ℝ) := C.omit (extendMap M) (C.left e a) a x *
    C.omit (extendMap M) (C.right e a) a x
  have hff : Continuous ff :=
    (continuous_omit C _ (depthHit_continuous C n) _ _).mul
      (continuous_omit C _ (depthHit_continuous C n) _ _)
  have hgg : Continuous gg :=
    (continuous_omit C _ (continuous_extendMap M) _ _).mul
      (continuous_omit C _ (continuous_extendMap M) _ _)
  change dist (∫ x in (0 : ℝ)..(t : ℝ), ff x) (∫ x in (0 : ℝ)..(t : ℝ), gg x) ≤ _
  rw [Real.dist_eq, ← integral_sub (hff.intervalIntegrable _ _) (hgg.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  have hb : ‖∫ x in (0 : ℝ)..(t : ℝ), ff x - gg x‖ ≤
      (2 * B * dist (C.depthMap n) M) * |(t : ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le t.2.1] at hx
    have hxt : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans t.2.2⟩
    rw [Real.norm_eq_abs]
    apply paired_lipschitz _ _ _ _ _ _ dist_nonneg hB
    · intro e a
      have h := depthHit_bounds C n e a x hxt
      exact ⟨h.1, h.2.trans hxt.2⟩
    · intro e a
      have h := limitHit_bounds C M hM ⟨x,hxt⟩ e a
      exact ⟨h.1, h.2.trans hxt.2⟩
    · intro e a
      rw [extendMap, clipTime_of_mem hxt]
      exact pointwise_dist_le (C.depthMap n) M ⟨x,hxt⟩ e a
  refine hb.trans ?_
  rw [sub_zero, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_right (by positivity) t.2.2

theorem limit_is_pairedOnUnit (C : Catalog (E := E) (T := T)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) (M : C(ClockWindow, (E × T) → ℝ))
    (hM : Tendsto C.depthMap atTop (𝓝 M)) :
    C.pairedOnUnit (extendMap M) := by
  intro e a t ht
  have h1 : Tendsto (fun n => C.depthHit (n+1) e a t) atTop
      (𝓝 (extendMap M e a t)) :=
    (extendMap_is_limit C M hM e a ⟨t,ht⟩).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => C.depthHit (n+1) e a t) atTop
      (𝓝 (∫ x in (0 : ℝ)..t, C.omit (extendMap M) (C.left e a) a x *
        C.omit (extendMap M) (C.right e a) a x)) := by
    rw [Metric.tendsto_atTop] at hM ⊢
    intro ε hε
    have hB1 : 0 < 2 * B + 1 := by positivity
    obtain ⟨N, hN⟩ := hM (ε / (2 * B + 1)) (div_pos hε hB1)
    refine ⟨N, fun n hn => ?_⟩
    refine (limitUpdate_dist_le C hB₀ hB M (Metric.tendsto_atTop.mpr hM) e a ⟨t,ht⟩ n).trans_lt ?_
    calc
      _ ≤ (2 * B + 1) * dist (C.depthMap n) M :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (2 * B + 1) * (ε / (2 * B + 1)) :=
        mul_lt_mul_of_pos_left (hN n hn) hB1
      _ = ε := mul_div_cancel₀ _ hB1.ne'
  exact tendsto_nhds_unique h1 h2

/-- The finite-depth probability recursion has a global continuous
extension whose restriction to [0,1] solves the exact physical Volterra
system. Convergence is simultaneous over all messages. -/
theorem exists_continuous_pairedOnUnit (C : Catalog (E := E) (T := T)) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B) :
    ∃ M : C(ClockWindow, (E × T) → ℝ),
      Tendsto C.depthMap atTop (𝓝 M) ∧ C.pairedOnUnit (extendMap M) ∧
      (∀ e a, Continuous (extendMap M e a)) ∧
      (∀ e a t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ extendMap M e a t ∧ extendMap M e a t ≤ t) := by
  obtain ⟨M,hM⟩ := depthMap_exists_limit C hB₀ hB
  exact ⟨M,hM,limit_is_pairedOnUnit C hB₀ hB M hM, continuous_extendMap M,
    fun e a t ht => limitHit_bounds C M hM ⟨t,ht⟩ e a⟩


end JSP960.BookPrivateCavity
