module

public import Response.SAT.GLimit
@[expose] public section
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Green
open Reflection Observation Disk.Geo
variable {A M N : ChannelLaw} {ρ σ : ER.Law} {d : ℝ} {μ ν : ChannelLaw}

theorem vector_hit (μ ν : ChannelLaw) (s i : ℕ) :
    vector (hit μ ν) s i = SAT.mixed μ 1 i * SAT.mixed ν 1 i -
      SAT.mixed μ (s+2) i * SAT.mixed ν (s+2) i := by
  let f (n : ℕ) (p : State) := mono n i p.1 * mono n i p.2
  have hf (n : ℕ) : Integrable (f n) (coupled μ ν) := by
    apply compact_int
    unfold f mono
    fun_prop
  have he (n : ℕ) : SAT.mixed μ n i * SAT.mixed ν n i = ∫ p, f n p ∂coupled μ ν :=
    (integral_prod_mul (mono n i) (mono n i)).symm
  rw [he,he,← integral_sub (hf _) (hf _)]
  unfold vector
  change (∫ p, loss s p.2.val * (1-p.1.val)^i ∂(coupled μ ν).map (pairWith avoid)) = _
  rw [integral_map (pair_cont avoid_cont).measurable.aemeasurable
    (show Continuous (fun p : Input => loss s p.2.val * (1-p.1.val)^i) by
      unfold loss; fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  simp only [loss,pairWith,avoid,stay,sub_sub_cancel,mul_pow,f,mono,pow_one]
  ring

def budget (c : ℕ → ℝ) (N : ChannelLaw) (i : ℕ × ℕ) :=
  coeff i.1 * (vector N i.1 i.2 ^ 2/c i.2)

theorem estimate {c : ℕ → ℝ} {v : ℝ} (hd : 0 ≤ d)
    (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val)
    (hu : ∀ᵐ p ∂A.toMeasure, End.bit p.2.val)
    (hc : ∀ i, 0 < c i) (ht : Bound ρ d c)
    (hv : HasSum (budget c N) v) :
    secondMark d M N A ≤ d*0.9036*v := by
  apply le_of_tendsto (square_limit d ha hm hn hr hs hb hu)
  filter_upwards with j
  have he : 2*d*squares ρ N j ≤ 0.9036*v := by
    have hh := hv.summable.sum_le_tsum (Finset.range j ×ˢ Finset.range j)
      (fun i _ => mul_nonneg (by unfold coeff; positivity) (div_nonneg (sq_nonneg _) (hc _).le))
    have hg := mul_le_mul_of_nonneg_left (hh.trans_eq hv.tsum_eq)
      (by norm_num : (0:ℝ) ≤ 0.9036)
    apply le_trans _ hg
    unfold squares
    rw [sum_product,mul_sum,mul_sum]
    apply sum_le_sum
    intro s _
    have ht' := mul_le_mul_of_nonneg_left (schur hd hr.1 hc ht j (vector N s))
      (show 0 ≤ coeff s by unfold coeff; positivity)
    simp only [← mul_sum]
    linarith only [ht']
  linarith only [mul_le_mul_of_nonneg_left he hd]
end Response.SAT.Green
#print axioms Response.SAT.Green.estimate
