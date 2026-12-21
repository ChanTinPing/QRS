module

public import ERHistoryContract
@[expose] public section

/-! Compactness and the gap estimate supply a scalar fixed point for
each sufficiently large cutoff. The infinite-degree fixed point is
not substituted into a finite-degree recursion. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Response.ER Macro
open scoped Classical Topology

theorem fixed_by_gap (T : ER.Law → ER.Law) (ct : Continuous T)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (lt : c < 1)
    (inv : ∀ P, wild P ≤ r → wild (T P) ≤ r)
    (contract : ∀ P Q C, Gap P Q C → 0 ≤ C → wild P ≤ r → wild Q ≤ r →
      Gap (T P) (T Q) (c*C)) :
    ∃ P, wild P ≤ r ∧ T P = P := by
  let R (n : ℕ) := T^[n] hard
  have step (n) : R (n+1) = T (R n) := Function.iterate_succ_apply' T n hard
  have mem (n : ℕ) : wild (R n) ≤ r := by
    induction n with
    | zero =>
      change wild hard ≤ r
      simpa [wild,hard,origin] using hr
    | succ n ih => rw [step]; exact inv _ ih
  have gaps (n : ℕ) : Gap (T (R n)) (R n) (c^n * 2) := by
    induction n with
    | zero => simpa using gap_initial (T (R 0)) (R 0)
    | succ n ih =>
      rw [step,pow_succ',mul_assoc]
      exact contract _ _ _ ih (by positivity) (inv _ (mem n)) (mem n)
  have compact : IsCompact {P : ER.Law | wild P ≤ r} :=
    (isClosed_le wild_cont continuous_const).isCompact
  have hits : ∃ᶠ n in atTop, R n ∈ {P : ER.Law | wild P ≤ r} :=
    (Eventually.of_forall mem).frequently
  obtain ⟨P,hP,h⟩ := compact.exists_mapClusterPt_of_frequently hits
  refine ⟨P,hP,?_⟩
  apply gap_unique (c:=0) le_rfl zero_lt_one
  intro C _ _ f L hL hf hl
  rw [zero_mul,mul_zero]
  let H (A : ER.Law) := |(∫ x, f x ∂(T A).toMeasure) - ∫ x, f x ∂A.toMeasure|
  have rd : Continuous (fun A : ER.Law => ∫ x, f x ∂A.toMeasure) :=
    ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f hf))
  have ch : Continuous H := ((rd.comp ct).sub rd).abs
  change H P ≤ 0
  by_contra! hp
  have often := h.frequently (ch.continuousAt.eventually
    (lt_mem_nhds (show H P / 2 < H P by linarith)))
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc lt).mul_const (2:ℝ)).const_mul L
  have tiny := lim.eventually (gt_mem_nhds (show L*(0*2) < H P/2 by linarith))
  obtain ⟨n,lo,hi⟩ := (often.and_eventually tiny).exists
  exact lo.not_ge ((gaps n f L hL hf hl).trans hi.le)

variable {k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include hl hw in
theorem eventual_fixed : ∀ᶠ l in atTop, ∃ P : ER.Law, Fixed (by omega : 2 ≤ k) hd P l ∧
    wild P ≤ 1/((k:ℝ)-1) := by
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  let r := 2/((k:ℝ)-1)
  have hm : 0 < (k:ℝ)-1 := by linarith
  have con : contraction k d r < 1 := (window_bound hx hw.1 hw.2).2.2
  have hk' : 2 ≤ k := by omega
  filter_upwards [(normalizer_tendsto hd).eventually (lt_mem_nhds con),
    (normalizer_tendsto hd).eventually (lt_mem_nhds (show (4:ℝ)/5 < 1 by norm_num))]
    with l big cut
  let T := clipped hk' hd l
  let c := contraction k d r / normalizer d l
  have pos := normalizer_pos hd l
  have nn : 0 ≤ c := by unfold c contraction; positivity
  have lt : c < 1 := (div_lt_one pos).mpr big
  have low (P : ER.Law) (hp : wild P ≤ r) : wild (T P) ≤ 1/((k:ℝ)-1) :=
    clipped_small hd hk hl hw cut.le hp
  have inv (P) (hp : wild P ≤ r) : wild (T P) ≤ r := (low P hp).trans
    (div_le_div_of_nonneg_right (by norm_num) hm.le)
  obtain ⟨P,hp,he⟩ := fixed_by_gap T (clipped_cont hk' hd l) (by unfold r; positivity)
    nn lt inv (fun _ _ _ => clipped_gap hd (by omega : 3 ≤ k))
  exact ⟨P,fixed_clipped hk' hd l he,he ▸ low P hp⟩

#print axioms eventual_fixed
end Response.ERLower.WordKernel
