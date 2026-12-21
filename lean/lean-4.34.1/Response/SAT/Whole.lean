module

public import Response.SAT.Improved
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {μ ν M N : ChannelLaw} {d : ℝ}

theorem convex_mark (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M)
    (hn : calibrated ρ N) :
    firstMark d M N (batch d M) ≤
      fee (batch d N) (batch d N)-fee (batch d M) (batch d M) := by
  have ha := flow hd hr hm hn
  have he := weighted_integral (second_cont hr ha hm hn)
    (series_continuous ha ha) (first_cont hr ha hm hn) (fun _ => first_mark ha)
    (fun _ => second_mark ha hr hm hn)
  have hg := poisson_gram hd hr hm hn
  have hh : 0 ≤ (∫ t in (0:ℝ)..1, (1-t)*secondMark d M N (batch d (along M N t))) := by
    refine intervalIntegral.integral_nonneg zero_le_one (fun t ht => ?_)
    apply mul_nonneg (sub_nonneg.mpr ht.2)
    simpa using hg t ht t ht 0 1
  rw [he,along_zero,endpoint] at hh
  have hf := fee_offset (hm.batch_law d) (hm.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  have hi := fee_offset (hn.batch_law d) (hn.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  linarith only [hh,hf,hi]

theorem whole_step (hd : 0 ≤ d) (hr : Regular ρ) (hs : SAT.scalar d ρ = ρ)
    (hm : Calibrated ρ μ) :
    (2*d/3)*(gap (transform d μ) μ + 2*gap μ (transform d μ)) ≤
      score d (transform d μ)-score d μ := by
  let ν := transform d μ
  have hn := admissible hr hs hm
  have he := convex_mark hd hr (calibrated_hit hm hm) (calibrated_hit hn hn)
  rw [batch_hit,batch_hit,firstMark] at he
  have hf := pair_diff hr hs hm hn hm
  have hz (Y : ChannelLaw) (hy : Calibrated ρ Y) :=
    fee_offset (hm.arm d) ((hm.arm d).push (hy.push hy avoid_cont avoid_affine) mult_cont
      mult_affine) (hr.safe_arm d) ((hr.safe_arm d).mult_push hr.avoid_safe)
  have hook : firstMark d (hit μ μ) (hit ν ν) (armPair d μ) =
      2*d*(edge ν ν ν - edge ν μ μ) := by
    rw [firstMark,← hf]
    unfold merge hit
    congr 1
    linarith only [hz ν hn,hz μ hm]
  rw [firstMark] at hook
  rw [hook] at he
  change (2*d/3)*(gap ν μ + 2*gap μ ν) ≤ score d ν-score d μ
  unfold score siteEntropy gap
  change 2*d*(edge ν ν ν-edge ν μ μ) ≤ siteEntropy d ν-siteEntropy d μ at he
  unfold siteEntropy at he
  rw [edge_cycle μ ν μ,edge_cycle ν μ ν,edge_cycle μ μ ν,edge_cycle ν ν μ]
  linarith only [he]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.whole_step
