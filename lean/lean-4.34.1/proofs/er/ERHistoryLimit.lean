module

public import ERHistoryFactory
@[expose] public section

/-! A bounded nonnegative moment sees at most the discarded Poisson
mass. Compactness and uniqueness of the small branch identify the
limit of the chosen truncated fixed laws and their scores. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Filter Finset Response.ER Macro
open scoped Classical Topology

variable {k l : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k)

theorem moment_error {P : ER.Law} (fixed : Fixed hk hd P l) (n : ℕ) :
    |moment P n - moment (transform hk hd.le P) n| ≤ 1 - normalizer d l := by
  let f (t : UnitInterval) := (1-t.val)^n
  have cf : Continuous f := by unfold f; fun_prop
  have bounds (t) : 0 ≤ f t ∧ f t ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr t.property.2) _,
      pow_le_one₀ (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1)⟩
  have pay : (∑ j ∈ range (l+1), poissonMass d j *
      ∫ u, f (message hk u) ∂listLaw P j) = moment P n * normalizer d l := by
    have eq := (clipped_read hk hd l P cf).trans (fixed f cf)
    rw [clipped_sum hk hd l P cf] at eq
    exact (div_eq_iff (normalizer_pos hd l).ne').mp eq
  have one (j) :
      0 ≤ (∫ u, f (message hk u) ∂listLaw P j) ∧ (∫ u, f (message hk u) ∂listLaw P j) ≤ 1 := by
    have pr : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
    have ii : Integrable (fun u => f (message hk u)) (listLaw P j) :=
      (cf.comp (continuous_message hk j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ⟨integral_nonneg (fun _ => (bounds _).1),by
      simpa using integral_mono ii (integrable_const 1) fun _ => (bounds _).2⟩
  have m : 0 ≤ moment P n ∧ moment P n ≤ 1 := by
    have ii : Integrable f P.toMeasure := cf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact ⟨integral_nonneg (fun t => (bounds t).1),by
      simpa [f,moment] using integral_mono ii (integrable_const 1) fun t => (bounds t).2⟩
  have h := mean_transform hk hd.le P cf
  have h' := (mass_total hd.le).sub h
  have a := h.summable.sum_le_tsum (range (l+1)) (fun i _ =>
    mul_nonneg (mass_nonneg hd.le _) (one i).1)
  have b := h'.summable.sum_le_tsum (range (l+1)) (fun i _ =>
    sub_nonneg.mpr (mul_le_of_le_one_right (mass_nonneg hd.le _) (one i).2))
  have c := (mass_total hd.le).summable.sum_le_tsum (range (l+1))
    (fun i _ => mass_nonneg hd.le i)
  have z : (∑ i ∈ range (l+1), poissonMass d i) = normalizer d l :=
    (Fin.sum_univ_eq_sum_range _ _).symm
  rw [h.tsum_eq,pay] at a
  rw [h'.tsum_eq,sum_sub_distrib,pay,z] at b
  rw [(mass_total hd.le).tsum_eq,z] at c
  change _ ≤ moment (transform hk hd.le P) n at a
  change _ ≤ 1 - moment (transform hk hd.le P) n at b
  rw [abs_le]
  constructor <;> nlinarith only [a,b,m.1,m.2,c]

variable (size : 100000000000001 ≤ k) (hl : 129 ≤ log k)
  (hw : d ∈ Set.Icc (ER.left k) (ER.right k))

include size hl hw in
theorem scalar_limit :
    ∃ P : ER.Law, wild P ≤ 1/((k:ℝ)-1) ∧ P = transform hk hd.le P ∧
      phi k d P = score k d ∧ Tendsto (scalar hd hk) atTop (𝓝 P) := by
  obtain ⟨_,P,unique,_,eq,_⟩ := variational_branch (by omega : 10000 ≤ k) (by linarith) hw
  have good := (unique P).mpr rfl
  refine ⟨P,good.1,good.2,eq.symm,?_⟩
  apply tendsto_nhds_of_unique_mapClusterPt
  intro Q hQ
  apply (unique Q).mp
  have ok := scalar_fixed hd hk size hl hw
  constructor
  · by_contra! h
    obtain ⟨l,lo,hi⟩ := ((hQ.frequently (wild_cont.continuousAt.eventually
      (lt_mem_nhds h))).and_eventually ok).exists
    exact lo.not_ge hi.2
  apply moment_ext
  intro n
  let cost (A : ER.Law) := |moment A n - moment (transform hk hd.le A) n|
  have cf : Continuous (fun t : UnitInterval => (1-t.val)^n) := by fun_prop
  have cm : Continuous (fun A => moment A n) :=
    ProbabilityMeasure.continuous_integral
      (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _ cf))
  have cc : Continuous cost := (cm.sub (continuous_transform hk hd.le cf)).abs
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  change cost Q ≤ 0
  by_contra! h
  have often := hQ.frequently (cc.continuousAt.eventually
    (lt_mem_nhds (show cost Q / 2 < cost Q by linarith)))
  have tiny := (normalizer_tendsto hd).eventually
    (lt_mem_nhds (show 1 - cost Q/2 < 1 by linarith))
  obtain ⟨l,lo,stat,hi⟩ := (often.and_eventually (ok.and tiny)).exists
  exact lo.not_ge ((moment_error hd hk stat.1 n).trans (by linarith))

include size hl hw in
theorem phi_scalar : Tendsto (fun l => phi k d (scalar hd hk l)) atTop (𝓝 (score k d)) := by
  obtain ⟨P,_,_,eq,lim⟩ := scalar_limit hd hk size hl hw
  rw [← eq]
  exact ((continuous_phi hk hd.le).tendsto _).comp lim

#print axioms phi_scalar
end Response.ERLower.WordKernel
