module

public import FVNear
public import FVLoss
public import FVScaleError
@[expose] public section

/-!
# One step of the finite-variance induction

The pair estimate is needed only for separated intervals. The short
path around a possible periodic boundary is included in the condition.
-/
namespace FVStep
open Real MeasureTheory ChainOrder Scales FVScale FVNear BlockLoss
noncomputable section

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ → ℝ} {s n L : ℕ}
  {β σ τ C : ℝ}

def Pairs (μ : Measure Ω) (X : Ω → ℕ → ℝ) (β σ τ C : ℝ) (L : ℕ) : Prop :=
  ∀ {s n a m z k : ℕ} {r : ℝ},
    s+n ≤ L → s ≤ a → a+m ≤ z → z+k ≤ s+n → 0 < m → 0 < k → 0 < r →
    (a:ℝ) + m + r ≤ z → (z:ℝ) + k + r ≤ (n:ℝ) + a →
    (∫ w, neg (meanOn (X w) a m * meanOn (X w) z k) ∂μ) ≤
      D (τ * (β * (n:ℝ)^(-σ)) * √((m:ℝ)*k)) +
        C * ((m:ℝ)*k) * (β * r^(-σ))^3

theorem descent (hp : Pairs μ X β σ τ C L)
    (hx : ∀ ω i, i < L → |X ω i| = 1) (hs : 1/2 < σ) (hu : σ < 1)
    (hτ : 0 < τ) (hC : 0 < C) (hb : 1 ≤ β) (hn : 0 < n) (he : s+n ≤ L)
    (hr : Ready σ τ (log n)) (hlarge : log β ≤ 2 * σ / 3 * log n) :
    ∃ a m : ℕ, a+m ≤ L ∧ 0 < m ∧ m < n ∧ log n / 12 ≤ log m ∧
      log m ≤ (1 - gap σ) * log n ∧
      deficit μ X s n ≤ deficit μ X a m + √(2 * constant σ C) / √(√(log n)) := by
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
  let : Nonempty (Fin b) := ⟨⟨0, hbr.1⟩⟩
  let q (w : Ω) (i : Fin b) := meanOn (X w) (s + off n b i) (len n b i)
  have hsize (i : Fin b) : 0 < len n b i ∧ x/4 ≤ len n b i ∧ (len n b i:ℝ) ≤ 2*x :=
    (sizes' i).2.2
  have hq (w : Ω) (i : Fin b) : |q w i| ≤ 1 :=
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
          _ ≤ ∫ _ : Ω, (1:ℝ) ∂μ := by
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
      have he' (w : Ω) : neg (q w i * q w i) = 0 :=
        max_eq_left (neg_nonpos.mpr (mul_self_nonneg _))
      simp only [he', integral_zero]
      linarith
    · simp only [mul_comm (q _ i)]
      linarith [ho j i h]
  obtain ⟨i,hi⟩ := FVLoss.worst (w := wt n b) (fun _ => by unfold wt; positivity)
    (weights hn hbr.1) (row s hn hr'.le) hall
  have hw (w : Ω) : avg (wt n b) (q w) = meanOn (X w) s n :=
    weighted_mean _ _ _ hbr.1 hbr.2.1
  simp only [hw] at hi
  obtain ⟨hm, hl, hh⟩ := hsize i
  have hmn : (len n b i : ℝ) < n := hh.trans_lt (hx₂.trans_lt hrn)
  obtain ⟨hlo, hhi⟩ := log_child hs hu hr hy hlarge hl hh
  refine ⟨_,_, (inside s n b i).trans he, hm, by exact_mod_cast hmn, hlo, hhi,
    hi.trans (add_le_add le_rfl ?_)⟩
  have hcap : c + 2*(8*(r/(n:ℝ))) ≤ constant σ C / √t := by
    have hc' := loss_cap hu hτ hC hr
    rw [exp_log hn'] at hc'
    change c + 16 * (r/(n:ℝ)) ≤ constant σ C / √t at hc'
    linarith
  have hconst : 0 ≤ constant σ C := by
    have hd := gap_pos hu
    unfold constant
    positivity
  rw [← sqrt_div (by positivity : 0 ≤ 2 * constant σ C), mul_div_assoc]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcap (by norm_num))

end
end FVStep
