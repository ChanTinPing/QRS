module

public import FVOrder
@[expose] public section

/-!
# Quantitative crossing and mean loss in finite variance

The outer probability space supplies the independent, possibly random
weights. The inner integral samples one disorder for both replicas.
The distance bound allows arbitrary rectangular arrays. The loss bound
uses the actual chain, including the full weight of the near pairs.
-/

namespace FVRateLoss
open MeasureTheory Real FiniteField SpinChain ChainOrder Scales FVScale FVNear BlockLoss
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ β τ C : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

set_option maxHeartbeats 450000 in
theorem independent {U I : Type} [Fintype U] [Fintype I]
    {p : Ω → U → ℝ} (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0)
    {H : (I → ℝ) → U → ℝ} (hH : ∀ x, Measurable (fun g => H g x))
    {f : U × U → ℝ} {a b : ℝ}
    (h : ∀ w : U → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x ≠ 0) →
      (∫ g, pair (Covariance.law w (H g) a) f ∂Measure.pi (fun _ : I => ν)) ≤ b) :
    (∫ ω, ∫ g, pair (Covariance.law (p ω) (H g) a) f
      ∂Measure.pi (fun _ : I => ν) ∂κ) ≤ b := by
  let F (z : Ω × (I → ℝ)) := pair (Covariance.law (p z.1) (H z.2) a) f
  have hm : Measurable F := by
    have hp' (x : U) : Measurable (fun z : Ω × (I → ℝ) => p z.1 x) :=
      (hp x).comp measurable_fst
    have hH' (x : U) : Measurable (fun z : Ω × (I → ℝ) => H z.2 x) :=
      (hH x).comp measurable_snd
    unfold F pair Covariance.mean Covariance.base Covariance.law Covariance.norm Covariance.ray
    fun_prop
  have hi : Integrable (fun ω => ∫ g, F (ω,g) ∂Measure.pi (fun _ : I => ν)) κ := by
    refine .of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (∑ z, |f z|) ?_
    filter_upwards [hv] with ω hω
    have hh (g : I → ℝ) : ‖F (ω,g)‖ ≤ ∑ z, |f z| := by
      let q := Covariance.law (p ω) (H g) a
      have hq (x) : 0 ≤ q x := by
        unfold q Covariance.law Covariance.norm Covariance.ray
        exact div_nonneg (mul_nonneg (hω.1 _) (exp_pos _).le)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (hω.1 _) (exp_pos _).le)
      have ht : ∑ x, q x = 1 := Covariance.law_total hω.1 hω.2 _ _
      have hb := Covariance.base_nonneg hq hq
      rw [Real.norm_eq_abs]
      change |∑ z, Covariance.base q q z * f z| ≤ ∑ z, |f z|
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
      rw [abs_mul, abs_of_nonneg (hb z)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
        (fun w _ => hb w) hz).trans_eq (Covariance.base_total ht ht))
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hh)).trans (by simp)
  have hle : ∀ᵐ ω ∂κ, (∫ g, F (ω, g) ∂Measure.pi (fun _ : I => ν)) ≤ b :=
    hv.mono fun ω hω => h (p ω) hω.1 hω.2
  exact (integral_mono_ae hi (integrable_const b) hle).trans_eq (by simp)

/-- The crossing distances can be any real numbers in [r,R]. For
instance one sign array may be identically one for a fixed exterior.
The same constants from FVCompare.crossing work at every size. -/
theorem rectangle {U I J : Type} [Fintype U] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {p : Ω → U → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0)
    (hc : FVCompare.Crossing ν τ C) (hb : 0 < β) (hs : 0 ≤ σ)
    {s : U → I → ℝ} {t : U → J → ℝ}
    (hu : ∀ x i, |s x i| = 1) (hw : ∀ x j, |t x j| = 1)
    {d : I × J → ℝ} {r R : ℝ} (hr : 0 < r) (hd : ∀ e, r ≤ d e ∧ d e ≤ R) :
    (∫ ω, ∫ g, pair
      (Covariance.law (p ω) (fun x => ∑ e : I × J, β * (d e)^(-σ) * g e *
        (s x e.1 * t x e.2)) 1)
      (fun z => max (-(((Fintype.card I : ℝ)⁻¹ * ∑ i, s z.1 i * s z.2 i) *
        ((Fintype.card J : ℝ)⁻¹ * ∑ j, t z.1 j * t z.2 j))) 0)
      ∂Measure.pi (fun _ : I × J => ν) ∂κ) ≤
    D (τ * β * R^(-σ) * √((Fintype.card I : ℝ) * Fintype.card J)) +
      C * ((Fintype.card I : ℝ) * Fintype.card J) * β^3 * r^(-3*σ) := by
  have hR : 0 < R := by
    obtain ⟨e⟩ := (inferInstance : Nonempty (I × J))
    exact (hr.trans_le (hd e).1).trans_le (hd e).2
  refine independent hp hv (fun _ => by fun_prop) ?_
  intro w h₁ h₂
  have hfit (e : I × J) :
      β * R^(-σ) ≤ β * (d e)^(-σ) ∧ β * (d e)^(-σ) ≤ β * r^(-σ) :=
    ⟨mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (hr.trans_le (hd e).1) (hd e).2 (neg_nonpos.mpr hs)) hb.le,
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr (hd e).1 (neg_nonpos.mpr hs)) hb.le⟩
  refine (hc w s t h₁ h₂ hu hw _ _ _ (by positivity) hfit).trans_eq ?_
  rw [mul_pow, ← rpow_mul_natCast hr.le, Nat.cast_ofNat,
    show -σ * 3 = -3 * σ by ring, mul_assoc τ β, ← mul_assoc _ (β^3)]


variable {L n s : ℕ}

/-- The loss of a parent of length n starting at s. Children of the
rounded subdivision have weights equal to their fractions of the length. -/
def lossAt (β σ : ℝ) (s n : ℕ) (X : ℕ → ℝ) : ℝ :=
  let x := (n:ℝ)^(σ + gap σ) / β
  let b := ⌈(n:ℝ) / x⌉₊
  (∑ i : Fin b, wt n b i * |meanOn X (s + off n b i) (len n b i)|) -
    |meanOn X s n|

private theorem loss_step {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure A} [IsProbabilityMeasure μ] {X : A → ℕ → ℝ}
    (hp : FVStep.Pairs μ X β σ τ C L)
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (hb : 1 ≤ β) (hn : 0 < n) (he : s+n ≤ L)
    (hr : Ready σ τ (log n)) (hlarge : log β ≤ 2 * σ / 3 * log n) :
    (∫ w, lossAt β σ s n (X w) ∂μ) ≤ √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) := by
  let t := log (n:ℝ)
  let x := size σ (log β) t
  let r := radius σ t
  let b := ⌈(n:ℝ) / x⌉₊
  have hb' : 0 < β := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by change 0 < log (n:ℝ); linarith [hr.one]
  have hy := log_nonneg hb
  obtain ⟨h₁,h₂,h₃,_⟩ := sizes hs hu hr hy hlarge
  have hx₁ : 1 ≤ x := h₁
  have hx₂ : 2*x ≤ r := h₂
  have hrn : r < (n:ℝ) := h₃.trans_eq (exp_log hn')
  have hxn : x ≤ (n:ℝ) := by linarith
  have hr' : 0 < r := exp_pos _
  have sizes' (i : ℕ) := child_size hx₁ hxn hn (show b = ⌈(n:ℝ) / x⌉₊ from rfl) (is_child n b i)
  have hbr := sizes' 0
  let q (w : A) (i : Fin b) := meanOn (X w) (s + off n b i) (len n b i)
  have hsize (i : Fin b) : 0 < len n b i ∧ x/4 ≤ len n b i ∧ (len n b i:ℝ) ≤ 2*x :=
    (sizes' i).2.2
  have hq (w : A) (i : Fin b) : |q w i| ≤ 1 :=
    mean_bound hx ((inside s n b i).trans he) (hsize i).1 w
  let c := localError σ τ C t
  have hc : 0 ≤ c := local_nonneg hC
  have ho (i j : Fin b) (hij : i < j) :
      (∫ w, neg (q w i * q w j) ∂μ) ≤ c + penalty s n b r i j := by
    rcases lt_or_ge (penalty s n b r i j) 1 with hnear | hnear
    · have hli := (hsize i).2.2
      have hlj := (hsize j).2.2
      have sep := separate hij (by linarith : (len n b i:ℝ) ≤ 2*r)
        (by linarith : (len n b j:ℝ) ≤ 2*r) hnear
      rw [← finish, ← finish] at sep
      refine (hp he (Nat.le_add_right s _) (consecutive s n b hij)
        (inside s n b j) (hsize i).1 (hsize j).1 hr' sep.1 sep.2).trans ?_
      exact (error_bound hs hu hτ hC hb' hn' ht.le hlarge
        (hsize i).2.1 (hsize j).2.1 hli hlj).trans (le_add_of_nonneg_right (penalty_nn _ _ _ _ _ _))
    · have ha : (∫ w, neg (q w i * q w j) ∂μ) ≤ 1 := by
        calc
          _ ≤ ∫ _ : A, (1:ℝ) ∂μ := by
            apply integral_mono Integrable.of_finite Integrable.of_finite
            intro w
            refine max_le zero_le_one ((neg_le_abs _).trans ?_)
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hq w j)).trans (hq w i)
          _ = 1 := by simp
      exact ha.trans (hnear.trans (le_add_of_nonneg_left hc))
  have hall (i j : Fin b) :
      (∫ w, neg (q w i * q w j) ∂μ) ≤ c + penalty s n b r i j + penalty s n b r j i := by
    have hi := penalty_nn s n b r i j
    have hj := penalty_nn s n b r j i
    rcases lt_trichotomy i j with h | h | h
    · exact (ho i j h).trans (le_add_of_nonneg_right hj)
    · subst j
      have he' (w : A) : neg (q w i * q w i) = 0 :=
        max_eq_left (neg_nonpos.mpr (mul_self_nonneg _))
      simp only [he', integral_zero]
      linarith
    · simp only [mul_comm (q _ i)]
      linarith [ho j i h]
  have hh := FVLoss.loss_bound (w := wt n b) (fun _ => by unfold wt; positivity)
    (weights hn hbr.1) (row s hn hr'.le) hall
  have hw (w : A) : avg (wt n b) (q w) = meanOn (X w) s n :=
    weighted_mean _ _ _ hbr.1 hbr.2.1
  have heq (w : A) : lossAt β σ s n (X w) = loss (wt n b) (q w) := by
    have hsize' : (n:ℝ)^(σ + gap σ) / β = x := by
      rw [rpow_def_of_pos hn',mul_comm (log (n:ℝ)),show x = exp ((σ + gap σ)*log n - log β)
        from rfl,exp_sub,exp_log hb']
    rw [loss,hw]
    unfold lossAt
    rw [hsize']
    rfl
  simp_rw [heq]
  refine hh.trans_eq ?_
  have hratio : r / (n:ℝ) = exp (-(gap σ*t)) := by
    change radius σ t / (n:ℝ) = _
    have hrt : (n:ℝ) = exp t := (exp_log hn').symm
    rw [radius,hrt,← exp_sub]
    congr 1
    ring
  have hd : τ * (n:ℝ)^(gap σ) / 4 = τ / 4 * exp (gap σ*t) := by
    rw [rpow_def_of_pos hn',mul_comm (log (n:ℝ))]
    unfold t
    ring
  have hrn' : (n:ℝ)^(-gap σ) = exp (-(gap σ*t)) := by
    rw [rpow_def_of_pos hn',mul_neg,mul_comm (log (n:ℝ))]
  rw [hd,hrn',hratio]
  unfold c localError
  congr 1
  ring

theorem cap (hu : σ < 1) (hτ : 0 < τ) (hC : 0 < C) (hn : 0 < n)
    (hr : Ready σ τ (log n)) :
    √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) ≤
      √(2 * constant σ C) / √(√(log n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcap : D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ) ≤
      constant σ C / √(log n) := by
    have h := loss_cap hu hτ hC hr
    rw [radius,← exp_sub,show (1-gap σ)*log n - log n = -(gap σ * log n) by ring,
      localError] at h
    rw [rpow_def_of_pos hn',rpow_def_of_pos hn',mul_neg,mul_comm (log (n:ℝ)),
      show τ * exp (gap σ * log n) / 4 = τ / 4 * exp (gap σ * log n) by ring]
    linarith
  have hconst : 0 ≤ constant σ C := by
    have hd := gap_pos hu
    unfold constant
    positivity
  rw [← sqrt_div (by positivity : 0 ≤ 2 * constant σ C), mul_div_assoc (2:ℝ) (constant σ C)]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcap (by norm_num))

/-- Mean loss of a single physical parent, before selecting any child.
The distance may be either the line distance or the periodic distance. -/
theorem large (per : Bool) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0)
    (hc : FVCompare.Crossing ν τ C) (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (hb : 1 ≤ β) (hn : 0 < n) (he : s+n ≤ L)
    (hr : Ready σ τ (log n)) (hlarge : log β ≤ 2 * σ / 3 * log n) :
    (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun z => lossAt β σ s n (site z)) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤
        √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) ∧
      √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) ≤
        √(2 * constant σ C) / √(√(log n)) := by
  refine ⟨independent hp hv (fun _ => by unfold energy; fun_prop) ?_,cap hu hτ hC hn hr⟩
  intro w h₁ h₂
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := FVOrder.replicas ν per β σ h₁ h₂
  have hpair : FVStep.Pairs ρ site β σ τ C L := by
    intro s n a m z k r he' ha haz hz hm' hk hr' hl' hu'
    rw [htest]
    exact FVRectangle.rectangle per (by linarith) (by linarith) hc
      h₁ h₂ he' ha haz hz hm' hk hr' hl' hu'
  have hh := loss_step hpair (fun z i _ => abs_site z i) hs hu hτ hC hb hn he hr hlarge
  rw [htest] at hh
  exact hh


/-- The constants work simultaneously for the crossing estimate
and every large-scale split with an arbitrary independent prior. -/
theorem rate (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ τ C : ℝ, 0 < τ ∧ 0 < C ∧ FVCompare.Crossing ν τ C ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ β ≥ (1:ℝ), log β ≤ 2 * σ / 3 * log n →
      ∀ (L s : ℕ), s+n ≤ L → ∀ (per : Bool)
        (A : Type*) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
        (p : A → Spin L → ℝ), (∀ x, Measurable (fun ω => p ω x)) →
        (∀ᵐ ω ∂ρ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) →
      (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
        (fun z => lossAt β σ s n (site z)) ∂Measure.pi (fun _ : Edge L => ν) ∂ρ) ≤
          √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) ∧
        √(2 * (D (τ * (n:ℝ)^(gap σ) / 4) + (4*C+16) * (n:ℝ)^(-gap σ))) ≤
          √(2 * constant σ C) / √(√(log n)) := by
  obtain ⟨τ,C,hτ,hC,hc⟩ := FVCompare.crossing hi hm hv
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (ht.eventually (ready_eventually hu τ))
  refine ⟨τ,C,hτ,hC,hc,max 1 N,?_⟩
  intro n hn β hb hlarge L s he per A m ρ hρ p hp hv'
  exact large per hp hv' hc hs hu hτ hC hb ((le_max_left 1 N).trans hn) he
    (hN n ((le_max_right 1 N).trans hn)) hlarge

end
end FVRateLoss
