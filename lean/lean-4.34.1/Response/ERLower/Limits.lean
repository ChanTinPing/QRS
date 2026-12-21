module

public import Response.ER.MixedRate
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

open Finset Filter Real Response.ER Response.ER.Profile
open scoped Topology
noncomputable section
namespace Response.ERLower

/-- A single subsequence works for a countable family of finite colour laws.
This includes the socket law as one extra index, without choosing incompatible subsequences. -/
theorem law_family_subsequence {J : Type*} {A : Type} [Countable J] [Fintype A]
    (Q : ℕ → J → Probe.Law A) :
    ∃ q : J → Probe.Law A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j a, Tendsto (fun i => (Q (φ i) j).w a) atTop (𝓝 ((q j).w a)) := by
  let u : ℕ → (J × A → ℝ) := fun i x => (Q i x.1).w x.2
  have hu (i : ℕ) : u i ∈ Set.Icc (0 : J × A → ℝ) 1 :=
    ⟨fun x => (Q i x.1).nonneg x.2,fun x =>
      (Finset.single_le_sum (f := (Q i x.1).w) (fun a _ => (Q i x.1).nonneg a)
        (mem_univ x.2)).trans_eq (Q i x.1).total⟩
  obtain ⟨w, hw, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hu
  have h (j : J) (a : A) : Tendsto (fun i => (Q (φ i) j).w a) atTop (𝓝 (w (j,a))) :=
    tendsto_pi_nhds.mp ht (j,a)
  have hs (j : J) : (∑ a, w (j,a)) = 1 := by
    have hz := tendsto_finsetSum univ (fun a _ => h j a)
    simp only [Probe.Law.total] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  exact ⟨fun j => ⟨fun a => w (j,a), fun a => hw.1 (j,a), hs j⟩,φ,hφ,h⟩

/-- Discrete varying weights: pointwise convergence plus matching total mass
suffices for bounded tests, which may themselves vary and converge pointwise.
The argument clips by the limiting mass, so it also applies directly to size bias. -/
theorem weighted_profile_limit {J : Type*} {w x : ℕ → J → ℝ} {q y : J → ℝ}
    {a : ℕ → ℝ} {m B : ℝ} (_hB : 0 ≤ B)
    (hw : ∀ i j, 0 ≤ w i j) (hq : ∀ j, 0 ≤ q j)
    (hs : ∀ i, HasSum (w i) (a i)) (hqs : HasSum q m)
    (ha : Tendsto a atTop (𝓝 m))
    (hwlim : ∀ j, Tendsto (fun i => w i j) atTop (𝓝 (q j)))
    (hxlim : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (y j)))
    (hx : ∀ i j, ‖x i j‖ ≤ B) :
    Tendsto (fun i => ∑' j, w i j * x i j) atTop (𝓝 (∑' j, q j * y j)) := by
  let v : ℕ → J → ℝ := fun i j => min (w i j) (q j)
  have hv₀ (i j) : 0 ≤ v i j := le_min (hw i j) (hq j)
  have hv₁ (i j) : v i j ≤ q j := min_le_right _ _
  have hv₂ (i j) : v i j ≤ w i j := min_le_left _ _
  have hvl (j : J) : Tendsto (fun i => v i j) atTop (𝓝 (q j)) := by
    simpa only [v,min_self] using (hwlim j).min (tendsto_const_nhds (x := q j))
  have hvs (i : ℕ) : Summable (v i) :=
    hqs.summable.of_norm_bounded (fun j => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hv₀ i j)] using hv₁ i j)
  have hvt : Tendsto (fun i => ∑' j, v i j) atTop (𝓝 m) := by
    rw [← hqs.tsum_eq]
    exact tendsto_tsum_of_dominated_convergence hqs.summable hvl
      (Eventually.of_forall fun i j => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hv₀ i j)] using hv₁ i j)
  have hbn (i j) : ‖v i j * x i j‖ ≤ B * q j := by
    rw [norm_mul,Real.norm_eq_abs (v i j),abs_of_nonneg (hv₀ i j),mul_comm B]
    exact mul_le_mul (hv₁ i j) (hx i j) (norm_nonneg _) (hq j)
  have hl : Tendsto (fun i => ∑' j, v i j * x i j) atTop (𝓝 (∑' j, q j * y j)) :=
    tendsto_tsum_of_dominated_convergence (hqs.mul_left B).summable
      (fun j => (hvl j).mul (hxlim j)) (Eventually.of_forall hbn)
  have hwx (i : ℕ) : Summable (fun j => w i j * x i j) :=
    ((hs i).mul_right B).summable.of_norm_bounded fun j => by
      rw [norm_mul,Real.norm_eq_abs (w i j),abs_of_nonneg (hw i j)]
      exact mul_le_mul_of_nonneg_left (hx i j) (hw i j)
  have hvx (i : ℕ) : Summable (fun j => v i j * x i j) :=
    (hqs.mul_left B).summable.of_norm_bounded (hbn i)
  let err : ℕ → ℝ := fun i => (∑' j, w i j * x i j) - (∑' j, v i j * x i j)
  have he (i : ℕ) : ‖err i‖ ≤ (a i - (∑' j, v i j)) * B := by
    change ‖(∑' j, w i j * x i j) - (∑' j, v i j * x i j)‖ ≤ _
    rw [← (hwx i).tsum_sub (hvx i)]
    apply tsum_of_norm_bounded (((hs i).sub (hvs i).hasSum).mul_right B)
    intro j
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (w i j - v i j),
      abs_of_nonneg (sub_nonneg.mpr (hv₂ i j))]
    exact mul_le_mul_of_nonneg_left (hx i j) (sub_nonneg.mpr (hv₂ i j))
  have hz : Tendsto (fun i => (a i - (∑' j, v i j)) * B) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using (ha.sub hvt).mul_const B
  have herror : Tendsto err atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) he hz)
  simpa only [err,sub_add_cancel,zero_add] using herror.add hl

theorem law_weight_le_one {A : Type} [Fintype A] (p : Probe.Law A) (a : A) : p.w a ≤ 1 :=
  (single_le_sum (f := p.w) (fun b _ => p.nonneg b) (mem_univ a)).trans_eq p.total

theorem entropy_tendsto {A : Type} [Fintype A] {P : ℕ → Probe.Law A} {p : Probe.Law A}
    (h : ∀ a, Tendsto (fun i => (P i).w a) atTop (𝓝 (p.w a))) :
    Tendsto (fun i => entropy (P i)) atTop (𝓝 (entropy p)) := by
  unfold entropy
  exact (tendsto_finsetSum univ fun a _ => (continuous_mul_log.tendsto _).comp (h a)).neg

theorem entropy_bound {A : Type} [Fintype A] (p : Probe.Law A) :
    ‖entropy p‖ ≤ (Fintype.card A : ℝ) := by
  have ha (a : A) : -(p.w a * log (p.w a)) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (p.nonneg a)
      (log_nonpos (p.nonneg a) (law_weight_le_one p a))),?_⟩
    rcases (p.nonneg a).eq_or_lt with h|h
    · simp [← h]
    have v := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv] at v
    have e := mul_le_mul_of_nonneg_left v h.le
    rw [mul_sub,mul_inv_cancel₀ h.ne',mul_one] at e
    linarith
  rw [entropy, ← sum_neg_distrib, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun a _ => (ha a).1)]
  simpa using sum_le_sum (f := fun a => -(p.w a * log (p.w a))) (g := fun _ => (1 : ℝ))
    (s := univ) (fun a _ => (ha a).2)

end Response.ERLower

#print axioms Response.ERLower.law_family_subsequence
#print axioms Response.ERLower.weighted_profile_limit
