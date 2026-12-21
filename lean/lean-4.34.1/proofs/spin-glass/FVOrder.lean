module

public import FVRectangle
public import FVInduction
public import FVTerminalAtoms
@[expose] public section

/-!
# The joint limit for centred couplings of finite positive variance

The disorder integral contains two draws with the same disorder.
It defines a single law on pairs of configurations, used throughout
the induction down to the terminal subintervals.
-/
namespace FVOrder
open MeasureTheory FiniteField ChainOrder SpinChain FVTerminal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ}
    {p : Spin L → ℝ} {σ β ε : ℝ}

def square (ν : Measure ℝ) (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) :=
  ∫ g, pair (Covariance.law p (energy per σ g) β)
    (fun w => overlap w ^ 2) ∂Measure.pi (fun _ : Edge L => ν)

theorem replicas [MeasurableSpace (Spin L)] [MeasurableSingletonClass (Spin L)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (per : Bool) (β σ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    ∃ ρ : Measure (Spin L × Spin L), IsProbabilityMeasure ρ ∧
      ∀ f : Spin L × Spin L → ℝ, (∫ z, f z ∂ρ) =
        ∫ g, pair (gibbs per β σ p g) f ∂iid ν (Edge L) := by
  let W := gibbs per β σ p
  let r (z : Spin L × Spin L) (g : Draw L) := Covariance.base (W g) (W g) z
  have hr (z : Spin L × Spin L) (g : Draw L) : 0 ≤ r z g :=
    Covariance.base_nonneg (gibbs_nonneg hp _) (gibbs_nonneg hp _) z
  have ht (g : Draw L) : ∑ z, r z g = 1 :=
    Covariance.base_total (gibbs_total hp hn _) (gibbs_total hp hn _)
  have hi (z : Spin L × Spin L) : Integrable (r z) (iid ν (Edge L)) := by
    refine .of_bound ?_ 1 (ae_of_all _ fun g => ?_)
    · exact ((measurable_gibbs per β σ p z.1).mul
        (measurable_gibbs per β σ p z.2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hr z g)]
      exact (Finset.single_le_sum (fun w _ => hr w g) (Finset.mem_univ z)).trans_eq (ht g)
  let m (z : Spin L × Spin L) := ∫ g, r z g ∂iid ν (Edge L)
  have hm (z : Spin L × Spin L) : 0 ≤ m z := integral_nonneg (hr z)
  have hm₁ : ∑ z, ENNReal.ofReal (m z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hm z)]
    unfold m
    rw [← integral_finsetSum _ (fun z _ => hi z)]
    simp [ht]
  let M := PMF.ofFintype (fun z => ENNReal.ofReal (m z)) hm₁
  refine ⟨M.toMeasure, inferInstance, ?_⟩
  intro f
  rw [M.integral_eq_sum]
  change _ = ∫ g, ∑ z, r z g * f z ∂iid ν (Edge L)
  rw [integral_finsetSum _ (fun z _ => (hi z).mul_const (f z))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_mul_const, smul_eq_mul]
  exact congrArg (fun t => t * f z) (ENNReal.toReal_ofReal (hm z))

theorem bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (per : Bool) (β σ : ℝ) (hL : 0 < L)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    0 ≤ square ν per β σ p ∧ square ν per β σ p ≤ 1 := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := replicas ν per β σ hp hn
  have he : square ν per β σ p = ∫ z, overlap z ^ 2 ∂ρ := (htest _).symm
  rw [he]
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), ?_⟩
  have h (z : Spin L × Spin L) : |overlap z| ≤ 1 :=
    mean_bound (X := site) (fun w i _ => abs_site w i) (Nat.zero_add L).le hL z
  refine (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
  exact fun z => (sq_le_one_iff_abs_le_one _).mpr (h z)

theorem finite_order (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, ∀ β ≥ B, ∀ L ≥ N, 0 < L →
      ∀ (per : Bool) (p : Spin L → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
      1 - square ν per β σ p ≤ ε := by
  obtain ⟨τ,C,hτ,hC,hcross⟩ := FVCompare.crossing hi hm hv
  obtain ⟨A,hA,hend⟩ := terminal ν hi hm hv
  obtain ⟨B,hB,N,h⟩ := FVStep.joint hs hu hτ hC hA (half_pos he)
  refine ⟨B,hB,N,?_⟩
  intro β hβ L hL hl per p hp hn
  have hb : 0 < β := lt_of_lt_of_le zero_lt_one (hB.trans hβ)
  have hs' : 0 ≤ σ := by linarith
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := replicas ν per β σ hp hn
  have hpair : FVStep.Pairs ρ site β σ τ C L := by
    intro s n a m z k r he' ha haz hz hm' hk hr hl' hu'
    rw [htest]
    exact FVRectangle.rectangle per hb hs' hcross hp hn he' ha haz hz hm' hk hr hl' hu'
  have hterminal : FVStep.Ends ρ site β σ A L := by
    intro s n hn' hes
    rw [deficit, integral_sub (integrable_const _) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, htest]
    exact hend hn' hes hb hs' per p hp hn
  have hx (w : Spin L × Spin L) (i : ℕ) (_ : i < L) := abs_site w i
  have hδ := h β hβ L hL hl ρ site hx hpair hterminal
  have heq : square ν per β σ p = ∫ z, overlap z ^ 2 ∂ρ := (htest _).symm
  have hh : (∫ z, 1 - overlap z ^ 2 ∂ρ) ≤ ∫ z, 2 * (1 - |overlap z|) ∂ρ := by
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro z
    change 1 - overlap z ^ 2 ≤ 2 * (1 - |overlap z|)
    nlinarith [sq_nonneg (1 - |overlap z|), sq_abs (overlap z)]
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul] at hh
  rw [heq]
  exact hh.trans ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem atomless_order [NullSingletonClass ν] (hi : Integrable id ν)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hs : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∀ L > 0,
      ∀ (per : Bool) (p : Spin L → ℝ), (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) →
      1 - square ν per β σ p ≤ ε := by
  obtain ⟨B,hB,N,h⟩ := finite_order hi hm hv hs hu he
  let f (L : ℕ) (β : ℝ) := ∀ (per : Bool) (p : Spin L → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) → 1 - square ν per β σ p ≤ ε
  have ht (L : ℕ) : ∃ b : ℝ, ∀ β ≥ b, 0 < L → f L β := by
    by_cases hl : 0 < L
    · obtain ⟨b, hb⟩ := atomless ν (σ := σ) (by linarith) hl he
      exact ⟨b, fun β hβ _ => hb β hβ⟩
    · exact ⟨0,fun _ _ h' => (hl h').elim⟩
  choose b hb using ht
  obtain ⟨M,hM⟩ := ((Finset.range N).image b).finite_toSet.bddAbove
  refine ⟨max B M, hB.trans (le_max_left _ _), ?_⟩
  intro β hβ L hl
  obtain ⟨hβ₁,hβ₂⟩ := max_le_iff.mp hβ
  rcases lt_or_ge L N with hlt | hge
  · exact hb L β (le_trans (hM (Finset.mem_image_of_mem b (Finset.mem_range.mpr hlt))) hβ₂) hl
  · exact h β hβ₁ L hge hl

end
end FVOrder
