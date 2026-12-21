module

public import QuantitativeChain
@[expose] public section

/-! # The loss on one specified interval of the Gaussian chain -/

namespace QuantitativeChainLoss
open MeasureTheory Real SpinChain ChainOrder Scales BlockLoss GaussianFloor QuantitativeChain
noncomputable section

variable {L s n : ℕ} {β σ : ℝ}

def count (n : ℕ) (σ : ℝ) := ⌈(n : ℝ)^(delta σ)⌉₊

def child (s n : ℕ) (σ : ℝ) (z : Spin L × Spin L) (i : Fin (count n σ)) :=
  meanOn (site z) (s + off n (count n σ) i) (len n (count n σ) i)

def splitLoss (s n : ℕ) (σ : ℝ) (z : Spin L × Spin L) :=
  mag (wt n (count n σ)) (child s n σ z) - |meanOn (site z) s n|

theorem lengths (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 2 ≤ n) :
    (2 ≤ count n σ ∧ count n σ ≤ n) ∧
    ∀ i : Fin (count n σ), 0 < len n (count n σ) i ∧
      (n : ℝ)^(1-delta σ)/4 ≤ len n (count n σ) i ∧
      (len n (count n σ) i : ℝ) ≤ (n : ℝ)^(ratio σ) := by
  have hd : 0 < delta σ := by unfold delta; linarith
  have hd' : delta σ ≤ 1 := by unfold delta; linarith
  exact ⟨branches hn hd hd', fun i => child_bounds hn hd hd' (is_child n (count n σ) i)⟩

theorem loss_eq (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 2 ≤ n)
    (z : Spin L × Spin L) :
    splitLoss s n σ z = loss (wt n (count n σ)) (child s n σ z) := by
  have ⟨⟨hl,hr⟩,_⟩ := lengths hσ hu hn
  unfold splitLoss loss child
  rw [weighted_mean _ _ _ (by omega : 0 < count n σ) hr]

theorem loss_pointwise (hσ : 0 ≤ σ) (hu : σ < 1) (hn : 2 ≤ n)
    (z : Spin L × Spin L) :
    let w := wt n (count n σ)
    let q := child s n σ z
    splitLoss s n σ z ^ 2 ≤ mag w q ^ 2 - meanOn (site z) s n ^ 2 ∧
    mag w q ^ 2 - meanOn (site z) s n ^ 2 =
      2 * ∑ i, ∑ j, w i * w j * neg (q i * q j) := by
  dsimp only
  rw [loss_eq hσ hu hn, loss_identity]
  have ⟨⟨hl,hr⟩,_⟩ := lengths hσ hu hn
  have hm : avg (wt n (count n σ)) (child s n σ z) = meanOn (site z) s n :=
    weighted_mean _ _ _ (by omega) hr
  rw [← hm, ← loss_identity]
  exact ⟨loss_sq (fun _ => by unfold wt; positivity) _, rfl⟩

theorem lossbound (hb : 0 < β) (hσ : 0 ≤ σ) (hu : σ < 1)
    (hn : 2 ≤ n) (he : s+n ≤ L)
    (periodic : Bool) (p : Spin L → ℝ) (hp : ∀ x, 0 ≤ p x) (hz : ∑ x, p x ≠ 0) :
    expect periodic β σ p (splitLoss s n σ) ≤ √(2 * D (β/4 * (n : ℝ)^(delta σ))) := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hz bond (amplitude periodic β σ)
  have hpair : PairBound ν site β σ L := by
    intro a u z t h₁ h₂ hs hh
    rw [htest]
    exact rectangle LocalField.positive periodic hb hσ hp hz h₁ h₂ hs hh
  have hd : 0 < delta σ := by unfold delta; linarith
  have hd' : delta σ ≤ 1 := by unfold delta; linarith
  have hs : 2 * delta σ = 1-σ := by unfold delta; ring
  let b := count n σ
  have ⟨⟨hl,_⟩,hsize⟩ := lengths hσ hu hn
  have hb' : 0 < b := by unfold b; omega
  let q := child (L := L) s n σ
  have hq (ω : Spin L × Spin L) (i : Fin b) : |q ω i| ≤ 1 :=
    mean_bound (X := site) (fun w j _ => abs_site w j)
      ((inside s n b i).trans he) (hsize i).1 ω
  have ho (i j : Fin b) (h : i < j) :
      (∫ ω, neg (q ω i * q ω j) ∂ν) ≤ D (β/4 * (n : ℝ)^(delta σ)) :=
    oriented hpair hb hd hd' hs hσ hn he (Nat.le_add_right s _)
      (inside s n b j) (consecutive s n b h) (is_child n b i) (is_child n b j)
  have heq (f) : expect periodic β σ p f = ∫ z, f z ∂ν := (htest f).symm
  rw [heq]
  simp only [loss_eq hσ hu hn]
  refine expected_loss (w := wt n b) (q := q) (fun _ => by unfold wt; positivity)
    (weights (by omega) hb') (fun _ => measurable_of_countable _) hq (D_nonneg _)
    (fun i j hij _ _ => ?_)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ho i j h
  · simp only [mul_comm (q _ i)]
    exact ho j i h

theorem lossbound_independent (hb : 0 < β) (hσ : 0 ≤ σ) (hu : σ < 1)
    (hn : 2 ≤ n) (he : s+n ≤ L)
    (periodic : Bool) {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (p : S → Spin L → ℝ) (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) :
    (∫ ω, expect periodic β σ (p ω) (splitLoss s n σ) ∂μ) ≤
      √(2 * D (β/4 * (n : ℝ)^(delta σ))) := by
  let f (ω : S) := expect periodic β σ (p ω) (splitLoss s n σ)
  let c := √(2 * D (β/4 * (n : ℝ)^(delta σ)))
  have hm : Measurable f := expect_measurable periodic β σ hp (splitLoss s n σ)
  have h : ∀ᵐ ω ∂μ, 0 ≤ f ω ∧ f ω ≤ c := by
    filter_upwards [hv] with ω hω
    refine ⟨?_,lossbound hb hσ hu hn he periodic (p ω) hω.1 hω.2⟩
    let : MeasurableSpace (Spin L) := ⊤
    let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
    obtain ⟨ν, hν, htest⟩ := replica_law hω.1 hω.2 bond (amplitude periodic β σ)
    exact (integral_nonneg (μ := ν) (f := splitLoss s n σ) fun z => by
      rw [loss_eq hσ hu hn]
      exact loss_nonneg (fun _ => by unfold wt; positivity) _).trans_eq (htest _)
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable c (by
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  exact (integral_mono_ae hi (integrable_const c) (h.mono fun _ hω => hω.2)).trans_eq
    (by simp [c])

end
end QuantitativeChainLoss
