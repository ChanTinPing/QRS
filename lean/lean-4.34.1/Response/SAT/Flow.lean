module

public import Response.SAT.Batch
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
open Observation

structure Flow (d : ℝ) (M N : ChannelLaw) (σ : Law) (A : ℝ → ChannelLaw) : Prop where
  valid : safe σ
  law : ∀ t, Calibrated σ (A t)
  diff : ∀ t ∈ segment, ∀ i j,
    HasDerivWithinAt (fun x => mixed (A x) i j)
      (d*(mixed (merge (A t) N) i j - mixed (merge (A t) M) i j)) segment t

variable {ρ σ τ : Law} {M N A₀ : ChannelLaw} {d t : ℝ} {A B : ℝ → ChannelLaw}

theorem flow (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N) :
    Flow d M N (armPrior d ρ) (fun x => batch d (along M N x)) := by
  refine ⟨hr.safe_arm d, fun x => (hm.line hn x).batch_law d,?_⟩
  intro t ht i j
  simp only [merge,mult_mixed,batch_moment hd]
  convert (((along_mixed M N ht i j).sub_const 1).const_mul d).exp using 1
  ring

theorem Flow.mark (ha : Flow d M N σ A) (hs : safe τ) (h : Calibrated τ A₀) :
    Flow d M N (pushScalar mult_cont σ τ) (fun x => merge (A x) A₀) := by
  refine ⟨ha.valid.mult_push hs, fun x => (ha.law x).push h mult_cont mult_affine,?_⟩
  intro t ht i j
  have he := (ha.diff t ht i j).mul_const (mixed A₀ i j)
  simp only [merge,mult_mixed] at he ⊢
  convert he using 1
  ring

theorem Flow.fail_change (ha : Flow d M N σ A) (ht : t ∈ segment) (i j : ℕ) :
    HasDerivWithinAt (fun x => fail (A x) i j)
      (d*(fail (merge (A t) N) i j - fail (merge (A t) M) i j)) segment t := by
  simp only [fail_eq]
  exact reverse_deriv (ha.diff t ht) i j

def delta (d : ℝ) (M N a b : ChannelLaw) (i : Index) :=
  d*((partialBill a (merge b N) i - partialBill a (merge b M) i) +
    (partialBill b (merge a N) i - partialBill b (merge a M) i))

theorem change (ha : Flow d M N σ A) (hb : Flow d M N τ B)
    (i : Index) (ht : t ∈ segment) :
    HasDerivWithinAt (fun x => partialBill (A x) (B x) i)
      (delta d M N (A t) (B t) i) segment t := by
  have h := ha.fail_change ht (i.1+2) i.2
  have g := hb.fail_change ht (i.1+2) i.2
  unfold delta partialBill
  convert (h.const_mul (coeff i.1)).mul g using 1
  ring

theorem delta_bound (ha : Flow d M N σ A) (hb : Flow d M N τ B) (i : Index) (t : ℝ) :
    ‖delta d M N (A t) (B t) i‖ ≤ ‖d‖ * (cover σ i + cover τ i) := by
  rw [delta,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have f {ζ : Law} {a : ChannelLaw} (h : Calibrated ζ a) (b c : ChannelLaw) :
      |partialBill a b i-partialBill a c i| ≤ cover ζ i := by
    obtain ⟨hl,hu⟩ := partial_bounds h b i
    obtain ⟨hl',hu'⟩ := partial_bounds h c i
    rw [abs_le]
    constructor <;> linarith
  exact (abs_add_le _ _).trans (add_le_add (f (ha.law t) _ _) (f (hb.law t) _ _))

theorem Flow.total (ha : Flow d M N σ A) (B : ChannelLaw) (t : ℝ) :
    HasSum (partialBill (A t) B) (seriesFee (A t) B) :=
  series_total ((ha.law t).safe ha.valid) B

theorem series_continuous (ha : Flow d M N σ A) (hb : Flow d M N τ B) :
    ContinuousOn (fun x => seriesFee (A x) (B x)) segment := by
  have hf := continuousOn_tsum (s := segment)
    (f := fun i x => partialBill (A x) (B x) i)
    (fun i x hx => (change ha hb i hx).continuousWithinAt)
    ha.valid.cover_sum.summable (by
      intro i x _
      obtain ⟨hl,hu⟩ := partial_bounds (ha.law x) (B x) i
      exact (Real.norm_of_nonneg hl).le.trans hu)
  exact hf.congr (fun x _ => (ha.total (B x) x).tsum_eq.symm)
end Response.SAT.Reflection
