module

public import FVExteriorSplit
public import FVTerminalOverlap
@[expose] public section

/-!
# Conditioning on the complement of a rectangle

The disorder is a product on all ordered pairs, with zero amplitudes
on the diagonal and the unused orientation. Freeze the complement,
including all external interactions of the two blocks. Their effect
is a nonnegative, nonzero spin prior.
-/
namespace FVCondition
open MeasureTheory SpinChain FiniteField Real
open FVExterior (μ chosen erase Key)
open FVTerminal (gibbs iid pair_int)
open InfiniteExterior (Ω)
noncomputable section

variable {L : ℕ} {I : Type} [Fintype I] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {p : Spin L → ℝ} {β σ : ℝ} {per : Bool}

def label (e : Edge L) : Key := (e.1.val,e.2.val)

theorem label_inj : Function.Injective (label (L := L)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [label] at h ⊢
  omega

def block (e : I → Edge L) (per : Bool) (β σ : ℝ)
    (g : I → ℝ) (x : Spin L) :=
  ∑ i, amplitude per β σ (e i) * g i * bond x (e i)

def prior (p : Spin L → ℝ) (per : Bool) (β σ : ℝ) (w : Ω) :=
  Covariance.ray p (energy per σ (chosen label w)) β

theorem prior_nn (hp : ∀ x, 0 ≤ p x) (per : Bool) (β σ : ℝ) (w : Ω) (x : Spin L) :
    0 ≤ prior p per β σ w x := mul_nonneg (hp x) (exp_pos _).le

theorem prior_sum (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    (per : Bool) (β σ : ℝ) (w : Ω) : ∑ x, prior p per β σ w x ≠ 0 :=
  (Covariance.norm_pos hp hn _ _).ne'

theorem energy_sum (per : Bool) (β σ : ℝ) (g : Edge L → ℝ) (x : Spin L) :
    β * energy per σ g x = ∑ e, amplitude per β σ e * g e * bond x e := by
  rw [energy, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [amplitude, bond]
  split <;> ring

theorem erase_at (e : I → Edge L) (w : Ω) (k : Edge L) :
    chosen label (erase (label ∘ e) w) k =
      if k ∈ Finset.univ.image e then 0 else chosen label w k := by
  have he : label k ∈ Set.range (label ∘ e) ↔ k ∈ Finset.univ.image e := by
    simp [Set.mem_range, Function.comp_def, label_inj.eq_iff]
  simp only [chosen,erase,he]

theorem decomposition {e : I → Edge L} (he : Function.Injective e)
    (per : Bool) (β σ : ℝ) (w : Ω) (x : Spin L) :
    β * energy per σ (chosen label w) x =
      β * energy per σ (chosen label (erase (label ∘ e) w)) x +
        block e per β σ (chosen (label ∘ e) w) x := by
  rw [energy_sum, energy_sum, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  let f (k : Edge L) := amplitude per β σ k * chosen label w k * bond x k
  have hf (k : Edge L) :
      amplitude per β σ k * chosen label w k * bond x k -
      amplitude per β σ k * chosen label (erase (label ∘ e) w) k * bond x k =
        if k ∈ Finset.univ.image e then f k else 0 := by
    rw [erase_at]
    split <;> simp [f]
  simp only [hf]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image he.injOn]
  rfl

theorem split_gibbs {e : I → Edge L} (he : Function.Injective e)
    (per : Bool) (β σ : ℝ) (p : Spin L → ℝ) (w : Ω) :
    gibbs per β σ p (chosen label w) =
      Covariance.law (prior p per β σ (erase (label ∘ e) w))
        (block e per β σ (chosen (label ∘ e) w)) 1 := by
  have hr : Covariance.ray p (energy per σ (chosen label w)) β =
      Covariance.ray (prior p per β σ (erase (label ∘ e) w))
        (block e per β σ (chosen (label ∘ e) w)) 1 := by
    funext x
    rw [Covariance.ray, decomposition he per β σ w, exp_add,
      Covariance.ray, one_mul, prior, Covariance.ray, mul_assoc]
  unfold gibbs Covariance.law Covariance.norm
  rw [hr]

set_option maxHeartbeats 400000 in
theorem condition {e : I → Edge L} (he : Function.Injective e)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0)
    {f : Spin L × Spin L → ℝ} {c : ℝ}
    (h : ∀ q : Spin L → ℝ, (∀ x, 0 ≤ q x) → (∑ x, q x ≠ 0) →
      (∫ g, pair (Covariance.law q (block e per β σ g) 1) f ∂iid ν I) ≤ c) :
    (∫ g, pair (gibbs per β σ p g) f ∂iid ν (Edge L)) ≤ c := by
  let key := label ∘ e
  let P := (μ ν).map (erase key)
  let := FVExterior.erase_prob ν key
  have hkey : Function.Injective key := label_inj.comp he
  have heq : (μ ν).map (chosen (label (L := L))) = iid ν (Edge L) := by
    unfold iid
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Key => ν) label_inj
  let F (z : Ω × (I → ℝ)) :=
    pair (Covariance.law (prior p per β σ z.1) (block e per β σ z.2) 1) f
  have hi : Integrable F (P.prod (iid ν I)) := by
    refine .of_bound ?_ (∑ z, |f z|) (ae_of_all _ fun z => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold F pair Covariance.mean Covariance.base Covariance.law Covariance.norm
        prior Covariance.ray energy chosen block
      fun_prop
    · let q := prior p per β σ z.1
      let m := Covariance.law q (block e per β σ z.2) 1
      have hq : ∀ x, 0 ≤ q x := prior_nn hp _ _ _ _
      have ht : ∑ x, m x = 1 := Covariance.law_total hq (prior_sum hp hn _ _ _ _) _ _
      have hm (x) : 0 ≤ m x := by
        unfold m Covariance.law Covariance.norm Covariance.ray
        exact div_nonneg (mul_nonneg (hq _) (exp_pos _).le)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (hq _) (exp_pos _).le)
      have hs := Covariance.base_total ht ht
      have hnn := Covariance.base_nonneg hm hm
      rw [Real.norm_eq_abs]
      change |∑ w, Covariance.base m m w * f w| ≤ _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      rw [abs_mul, abs_of_nonneg (hnn w)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
        (fun j _ => hnn j) hw).trans_eq hs)
  have hmap : (μ ν).map (fun ω => (erase key ω, chosen key ω)) = P.prod (iid ν I) :=
    FVExterior.split_law ν hkey
  have hhi := hi
  rw [← hmap] at hhi
  have hi' := pair_int (per := per) (β := β) (σ := σ) (ν := ν) hp hn f
  rw [← heq] at hi' ⊢
  rw [integral_map (FVExterior.measurable_chosen label).aemeasurable hi'.aestronglyMeasurable]
  simp only [split_gibbs he]
  change (∫ ω, F (erase key ω, chosen key ω) ∂μ ν) ≤ c
  rw [← integral_map ((FVExterior.measurable_erase key).prodMk
    (FVExterior.measurable_chosen key)).aemeasurable hhi.aestronglyMeasurable, hmap,
    integral_prod F hi]
  have hbound (w : Ω) : (∫ g, F (w, g) ∂iid ν I) ≤ c :=
    h (prior p per β σ w) (prior_nn hp per β σ w) (prior_sum hp hn per β σ w)
  refine (integral_mono hi.integral_prod_left (integrable_const c) hbound).trans_eq ?_
  simp [P]

end
end FVCondition
