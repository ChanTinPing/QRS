module

public import ERHistoryConcentration
@[expose] public section

/-! The finite table of conditional means has the same weak limit as
the true scalar distribution. This also transfers the score. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical Topology

variable {l : ℕ}

def centreLaw (H : History l) : ER.Law := by
  let Q : H.J → Measure UnitInterval := fun i =>
    ENNReal.ofReal (H.ν.w i) • (crushed (H.U i)).toMeasure
  refine ⟨Measure.sum Q,⟨?_⟩⟩
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Q,_root_.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => H.ν.nonneg i),Probe.Law.total,
    ENNReal.ofReal_one]

theorem centre_mix (H : History l) : Mixture H.ν (crushed ∘ H.U) (centreLaw H) := by
  intro f cf
  have int : Integrable f (centreLaw H).toMeasure :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold centreLaw at int
  simp only [ProbabilityMeasure.coe_mk] at int
  have h := (hasSum_integral_measure int).tsum_eq
  rw [tsum_fintype] at h
  refine Eq.trans ?_ h
  rw [avg]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (H.ν.nonneg i)]
  rfl

theorem centre_read (H : History l) {f : UnitInterval → ℝ} (cf : Continuous f) :
    (∫ t, f t ∂(centreLaw H).toMeasure) = avg H.ν (fun i => f (centre (H.U i))) := by
  rw [← centre_mix H f cf]
  simp [crushed]

theorem centre_gap (H : History l) {P : ER.Law} (mix : Mixture H.ν H.U P) :
    Gap (centreLaw H) P (spread H) := by
  intro f L hL cf hl
  rw [← centre_mix H f cf,← mix f cf,spread,← Probe.scale]
  simp only [avg,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (H.ν.nonneg i),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (crush_gap (H.U i) f L hL cf hl) (H.ν.nonneg i)

theorem gap_limit {Q P : ℕ → ER.Law} {A : ER.Law} {δ : ℕ → ℝ}
    (hp : Tendsto P atTop (𝓝 A)) (tiny : Tendsto δ atTop (𝓝 0))
    (ok : ∀ᶠ i in atTop, Gap (Q i) (P i) (δ i)) : Tendsto Q atTop (𝓝 A) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro B hB
  apply gap_unique (c:=0) le_rfl zero_lt_one
  intro C _ _ f L hL cf hl
  rw [zero_mul,mul_zero]
  let read (R : ER.Law) := ∫ t, f t ∂R.toMeasure
  have cr : Continuous read := ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f cf))
  let a := |read B - read A|
  change a ≤ 0
  by_contra! h
  have near (R : ER.Law) : ∀ᶠ S in 𝓝 R, |read S - read R| < a/3 := by
    exact (cr.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (show |read R - read R| < a/3 by simp; linarith))
  have small := (tiny.const_mul L).eventually (gt_mem_nhds
    (show L*0 < a/3 by linarith))
  obtain ⟨i,u,v,w,g⟩ := ((hB.frequently (near B)).and_eventually
    ((hp.eventually (near A)).and (small.and ok))).exists
  have bd : |read (Q i) - read (P i)| ≤ L*δ i := g f L hL cf hl
  have uv := abs_sub_le (read B) (read (Q i)) (read A)
  rw [abs_sub_comm (read B) (read (Q i))] at uv
  have vw := abs_sub_le (read (Q i)) (read (P i)) (read A)
  change |read (Q i) - read B| < a/3 at u
  change |read (P i) - read A| < a/3 at v
  change L*δ i < a/3 at w
  unfold a at *
  linarith only [u,v,w,bd,uv,vw]

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))
    (D : ℕ → ℕ) (grows : Tendsto D atTop atTop)

include size hl hw grows in
theorem centres_limit {P : ER.Law} (h : Tendsto (scalar hd hk) atTop (𝓝 P)) :
    Tendsto (fun l => centreLaw (chosen hd hk D l)) atTop (𝓝 P) :=
  gap_limit h (spread_limit hd hk size hl hw D grows)
    ((chosen_exact hd hk size hl hw D).mono fun _ exact' => centre_gap _ exact'.1)

include size hl hw grows in
theorem phi_centre :
    Tendsto (fun l => phi k d (centreLaw (chosen hd hk D l))) atTop (𝓝 (score k d)) := by
  obtain ⟨P,_,_,eq,lim⟩ := scalar_limit hd hk size hl hw
  rw [← eq]
  exact ((continuous_phi hk hd.le).tendsto _).comp (centres_limit hd hk size hl hw D grows lim)

#print axioms phi_centre
end Response.ERLower.WordKernel
