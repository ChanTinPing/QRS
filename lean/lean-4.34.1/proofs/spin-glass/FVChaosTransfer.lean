module

public import FVChaosCorners
@[expose] public section

/-!
# Moving a local discrepancy to each specified site

If a word has vanishing expectation for two distinct values of an
internal bond, multiplying the word by the bond spin product still
gives vanishing expectation. Four corners supply two successive changes
through a fresh intermediate vertex. This argument is valid for laws
with atoms, with no choice of a disorder-dependent subsequence.
-/

namespace FVChaos
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight ChainBoundary Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

def mean (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) (ω : Ω) :=
  moment β σ (left j n) (project (BoundaryGap.size n) (left j n) σ ω) 1 w

def vanishes (β σ : ℝ) (j : Selection) (w : List ℤ) : Set Ω :=
  {ω | Tendsto (fun n => mean β σ j w n ω) atTop (𝓝 0)}

theorem measurable_mean (β σ : ℝ) (j : Selection) (w : List ℤ) (n : ℕ) :
    Measurable (mean β σ j w n) := by
  have hm : Measurable (fun d : Draw (BoundaryGap.size n) => moment β σ (left j n) d 1 w) := by
    unfold moment Covariance.mean law Covariance.law Covariance.norm Covariance.ray
      charge SpinChain.energy
    fun_prop
  exact hm.comp (measurable_project _ _ _)

theorem measurable_vanishes (β σ : ℝ) (j : Selection) (w : List ℤ) :
    MeasurableSet (vanishes β σ j w) :=
  measurableSet_tendsto (𝓝 0) (measurable_mean β σ j w)

private theorem nonzero_B (hb : 0 < β) (σ : ℝ) (ω : Ω) {i : Key} (hi : i.1 < i.2)
    {a : ℝ} (ha : ω i ≠ a) : B (BoundaryTail.shift β σ ω i a) ≠ 0 := by
  intro hz
  unfold B at hz
  have he := Real.exp_injective (show exp (BoundaryTail.shift β σ ω i a) =
      exp (-BoundaryTail.shift β σ ω i a) by linarith)
  have h₀ : BoundaryTail.shift β σ ω i a = 0 := by linarith
  rw [BoundaryTail.shift, ite_eq_left hi] at h₀
  have hd : 0 < (i.2-i.1).toNat := by omega
  exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr ha.symm)) h₀

private theorem edge (hb : 0 < β) (hj : Middle j) (ω : Ω) {i : Key} (hi : i.1 < i.2)
    {a : ℝ} (ha : ω i ≠ a) {w : List ℤ} (h : ω ∈ vanishes β σ j w)
    (h' : Function.update ω i a ∈ vanishes β σ j w) :
    ω ∈ vanishes β σ j (i.1 :: i.2 :: w) := by
  let r := BoundaryTail.shift β σ ω i a
  let f := fun n => mean β σ j w n (Function.update ω i a)
  let g := fun n => mean β σ j [i.1,i.2] n ω
  let k := fun n => mean β σ j (i.1 :: i.2 :: w) n ω
  have hr : B r ≠ 0 := nonzero_B hb σ ω hi ha
  have ht : Tendsto f atTop (𝓝 0) := h'
  have ht' : Tendsto (fun n => mean β σ j w n ω) atTop (𝓝 0) := h
  have hmul : Tendsto (fun n => f n * (A r + B r * g n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hh : Tendsto (fun n => |f n| * (|A r| + |B r|)) atTop (𝓝 0) := by
      simpa using ht.abs.mul_const (|A r| + |B r|)
    refine squeeze_zero (fun _ => abs_nonneg _) ?_ hh
    intro n
    rw [Function.comp_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (moment_abs _ _ _ _ _ _)
  have hz : Tendsto (fun n => B r * k n) atTop (𝓝 0) := by
    have ht₀ := hmul.sub (ht'.const_mul (A r))
    rw [mul_zero, sub_zero] at ht₀
    apply ht₀.congr'
    filter_upwards [eventually_atTop.mpr (exhaust hj i.1),
      eventually_atTop.mpr (exhaust hj i.2)] with n hi₁ hi₂
    have he := field_update (L := BoundaryGap.size n) (e := i) hi₁.1 hi₂.2 σ ω a
    exact sub_eq_iff_eq_add'.mpr
      (moment_reweight he (BoundaryTail.energy_change hi₁ hi₂ β σ ω a) w 1)
  change Tendsto k atTop (𝓝 0)
  simpa only [mul_div_cancel_left₀ _ hr, zero_div] using hz.div_const (B r)

private theorem cancel (β σ : ℝ) (j : Selection) (a b r : ℤ) (w : List ℤ) :
    vanishes β σ j (a :: r :: b :: r :: w) = vanishes β σ j (a :: b :: w) := by
  have hc {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) :
      word z x (a :: r :: b :: r :: w) = word z x (a :: b :: w) := by
    change bit z a x * (bit z r x * (bit z b x * (bit z r x * word z x w))) =
      bit z a x * (bit z b x * word z x w)
    rw [mul_left_comm (bit z r x) (bit z b x), ← mul_assoc (bit z r x),
      ← sq, ← sq_abs, bit_abs, one_pow, one_mul]
  simp only [vanishes, mean, moment, hc]

theorem pair_transfer (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hb : 0 < β) (hj : Middle j) (a b : ℤ) (w : List ℤ) :
    ∀ᵐ ω ∂μ ν, ω ∈ vanishes β σ j w → ω ∈ vanishes β σ j (a :: b :: w) := by
  by_cases hab : a = b
  · subst b
    have hc {L : ℕ} (z : ℤ) (x : SpinChain.Spin L) :
        word z x (a :: a :: w) = word z x w := by
      change bit z a x * (bit z a x * word z x w) = _
      rw [← mul_assoc, ← sq, ← sq_abs, bit_abs, one_pow, one_mul]
    simp only [vanishes, mean, moment, hc, imp_self, eventually_true]
  let E := vanishes β σ j w \ vanishes β σ j (a :: b :: w)
  have he : MeasurableSet E := (measurable_vanishes _ _ _ _).inter
    (measurable_vanishes _ _ _ _).compl
  rw [ae_iff]
  simp only [not_imp]
  change μ ν E = 0
  by_contra hp
  obtain ⟨F,hF⟩ := four_corners hi hm hv he hp
  obtain ⟨r,hr⟩ := exists_gt ((insert a (insert b (F.image Prod.snd))).sup' (by simp) id)
  have hr' (u : ℤ) (hu : u ∈ insert a (insert b (F.image Prod.snd))) : u < r :=
    lt_of_le_of_lt (Finset.le_sup' id hu) hr
  have ha : a < r := hr' a (by simp)
  have hb' : b < r := hr' b (by simp)
  have hne (c : ℤ) : (c,r) ∉ F := fun h => (lt_irrefl r) (hr' r
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd h))))
  obtain ⟨ω,hω,x,y,hx,hy,h₁,h₂,h₃⟩ := hF (a,r) (hne _) (b,r) (hne _)
  have ht := edge hb hj ω (i := (b,r)) hb' hy hω.1 h₂.1
  have hy' : Function.update ω (a,r) x (b,r) ≠ y := by
    rw [Function.update_of_ne (by simp [Ne.symm hab] : (b,r) ≠ (a,r))]
    exact hy
  have ht' := edge hb hj (Function.update ω (a,r) x) (i := (b,r)) hb' hy' h₁.1 h₃.1
  have hs := edge hb hj ω (i := (a,r)) ha hx ht ht'
  exact hω.2 ((cancel β σ j a b r w) ▸ hs)


end
end FVChaos
