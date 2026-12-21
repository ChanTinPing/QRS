module

public import FVExteriorMiddle
public import LocalSeparation
@[expose] public section

/-!
# Low-temperature failure of weak uniqueness

The two exterior conditions use the same couplings. A deterministic
nested sequence witnesses failure of coalescence in probability at
the origin and almost sure failure on the countable family of local
spin products.
-/

namespace FVExterior
open MeasureTheory Filter SpinChain ChainBoundary BoundaryGap SpinReweight
open InfiniteExterior (Ω naturalCut)
open WeakUniqueness (contrast originMag)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ β τ C : ℝ}

theorem field_update {z : ℤ} {e : ℤ × ℤ}
    (hi : z ≤ e.1) (hj : e.2 < z + L) (σ : ℝ) (ω : Ω) (a : ℝ) :
    (project L z σ ω).2 = (project L z σ (Function.update ω e a)).2 := by
  funext i
  have h₁ (k : ℕ) : (z - 1 - k, z + i.val) ≠ e := by
    intro h
    have := congrArg Prod.fst h
    simp only at this
    omega
  have h₂ (k : ℕ) : (z + i.val, z + L + k) ≠ e := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  simp only [project, field, naturalCut, Function.update_of_ne (h₁ _),
    Function.update_of_ne (h₂ _)]

namespace Local
open BoundaryTail (shift energy_change)

def test (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) (ω : Ω) :=
  delta β σ (left j n) (project (BoundaryGap.size n) (left j n) σ ω) w

def E (β σ : ℝ) (j : Selection) : Set Ω :=
  {ω | ∀ w : List ℤ, Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0)}

theorem measurable_test (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) :
    Measurable (test β σ j w n) := by
  have hm : Measurable (fun d : Draw (BoundaryGap.size n) => delta β σ (left j n) d w) := by
    unfold delta moment Covariance.mean law Covariance.law Covariance.norm Covariance.ray
      charge energy
    fun_prop
  exact hm.comp (measurable_project _ _ _)

theorem measurable (β σ : ℝ) (j : Selection) : MeasurableSet (E β σ j) := by
  rw [E, Set.ofPred_forall]
  exact MeasurableSet.iInter fun w =>
    measurableSet_tendsto (𝓝 0) (measurable_test β σ j w)

theorem origin {β σ : ℝ} {j : Selection} {ω : Ω} (h : ω ∈ E β σ j) :
    Tendsto (fun n => WeakUniqueness.contrast project β σ j n ω) atTop (𝓝 0) := by
  have he (n : ℕ) : test β σ j [0] n ω = WeakUniqueness.contrast project β σ j n ω := by
    have hh (x : Spin (BoundaryGap.size n)) : bit (left j n) 0 x = sign x (j n) := by
      simp [bit, left]
    simp only [test, delta, moment, word, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hh, WeakUniqueness.contrast, WeakUniqueness.originMag, mag, vec]
  simp only [← he]
  exact h [0]

/-- A change to one coordinate cannot destroy agreement on all words.
The two endpoint coordinates eventually lie in every interval. Then the
exterior fields agree identically and only the internal tilt is changed. -/
theorem stable {β σ : ℝ} {j : Selection} (hj : Middle j)
    (ω : Ω) (e : ℤ × ℤ) (a : ℝ) (h : ω ∈ E β σ j) : Function.update ω e a ∈ E β σ j := by
  intro w
  let r := shift β σ ω e a
  let f (n : ℕ) := (|A r * test β σ j w n ω +
      B r * test β σ j (e.1 :: e.2 :: w) n ω| +
      |B r * test β σ j [e.1, e.2] n ω|) / (A r - |B r|)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h₁ := (h w).const_mul (A r)
    have h₂ := (h (e.1 :: e.2 :: w)).const_mul (B r)
    have h₃ := (h [e.1,e.2]).const_mul (B r)
    simpa only [mul_zero, add_zero, abs_zero, zero_div] using
      (((h₁.add h₂).abs).add h₃.abs).div_const (A r - |B r|)
  obtain ⟨n₁, h₁⟩ := exhaust hj e.1
  obtain ⟨n₂, h₂⟩ := exhaust hj e.2
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop n₂] with n hn₁ hn₂
  have hi := h₁ n hn₁
  have hk := h₂ n hn₂
  have he : (project (BoundaryGap.size n) (left j n) σ ω).2 =
      (project (BoundaryGap.size n) (left j n) σ (Function.update ω e a)).2 :=
    field_update (e := e) hi.1 hk.2 σ ω a
  exact reweight he (energy_change hi hk β σ ω a) w

theorem nonmerging {j : Selection} (hj : Middle j)
    (hn : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ ν, ∃ w : List ℤ, (∀ᶠ n in atTop, ∀ i ∈ w, i ∈ block j n) ∧
      ¬ Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0) := by
  have hz : μ ν (E β σ j) = 0 :=
    TailInvariant.null (fun _ : ℤ × ℤ => ν) (measurable β σ j)
      (TailInvariant.stable_of_update (stable hj)) (fun _ h => origin h) hn
  have he : ∀ᵐ ω ∂μ ν, ω ∉ E β σ j := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hz
  filter_upwards [he] with ω hω
  obtain ⟨w,hw⟩ := not_forall.mp (show ¬ ∀ w : List ℤ,
    Tendsto (fun n => test β σ j w n ω) atTop (𝓝 0) from hω)
  exact ⟨w,BoundaryTail.eventually_inside hj w,hw⟩

end Local

def Separation (ν : Measure ℝ) (σ β : ℝ) : Prop :=
  (∀ᵐ ω ∂μ ν, ∀ (L : ℕ) (z : ℤ) (i : Fin L),
    Tendsto (fun n => naturalCut z σ i n ω) atTop (𝓝 ((project L z σ ω).2 i))) ∧
  ∃ j : Selection, Middle j ∧ Monotone (block j) ∧
    (∀ x : ℤ, ∃ N, ∀ n ≥ N, x ∈ block j n) ∧
    (∀ n, left j n + (j n).val = 0) ∧
    (∀ᶠ n in atTop, 2 ≤ ∫ ω, contrast project β σ j n ω ^ 2 ∂μ ν) ∧
    (¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0)) ∧
    (¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0)) ∧
    (¬ ∀ᵐ ω ∂μ ν, ∃ m : ℝ,
      Tendsto (fun n => originMag project β σ j 1 n ω) atTop (𝓝 m) ∧
      Tendsto (fun n => originMag project β σ j (-1) n ω) atTop (𝓝 m)) ∧
    (∀ᵐ ω ∂μ ν, ∃ w : List ℤ, (∀ᶠ n in atTop, ∀ i ∈ w, i ∈ block j n) ∧
      ¬ Tendsto (fun n => Local.test β σ j w n ω) atTop (𝓝 0))

/-- The finite-variance chain with deterministic plus and minus exteriors.
Only the finite-volume comparison and the uniform internal estimate enter
as inputs. The first-moment assumption and the sign of the error constant
are listed for compatibility with the finite-volume statement. -/
theorem weak_uniqueness (_hi : Integrable id ν)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hσ : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (ht : 0 < τ) (_hc : 0 < C)
    (hcross : FVCompare.Crossing ν τ C) (hl : Large ν σ β) :
    Separation ν σ β := by
  obtain ⟨j,hj,he⟩ := selection hσ hu hm hv hb ht hcross hl
  have hf (n : ℕ) : Measurable (contrast project β σ j n) :=
    (measurable_difference β σ (j n)).comp (measurable_project _ _ _)
  have hp : ¬ TendstoInMeasure (μ ν) (contrast project β σ j) atTop (fun _ => 0) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    intro h
    exact no_convergence (f := contrast project β σ j ∘ (fun n => n + N))
      (fun _ => hf _) (fun n _ => abs_difference β σ (j (n+N)) _)
      (fun n => hN (n+N) (Nat.le_add_left _ _)) (h.comp (tendsto_add_atTop_nat N))
  have ha : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => contrast project β σ j n ω) atTop (𝓝 0) :=
    fun h => hp (tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) h)
  refine ⟨all_exteriors_ae hσ hm hv,j,hj,nested hj,exhaust hj,at_origin j,he,hp,ha,?_,
    Local.nonmerging hj ha⟩
  intro h
  apply ha
  filter_upwards [h] with ω hω
  obtain ⟨m,hm₁,hm₂⟩ := hω
  simpa only [contrast, sub_self] using hm₁.sub hm₂

end
end FVExterior
