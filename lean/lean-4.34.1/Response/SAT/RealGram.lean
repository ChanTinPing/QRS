module

public import Response.SAT.Orient
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ σ τ : Law} {M N : ChannelLaw} {d : ℝ} {A B : ℝ → ChannelLaw}

theorem poisson_gram (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N) :
    Gram (fun x => secondMark d M N (batch d (along M N x))) := by
  let f := fun t => stamp hr (hr.safe_arm (d/2)) ((hm.line hn t).batch_law (d/2)) hm hn
  refine halves (fun t => laws (f t)) (fun _ => sign d)
    (fun t _ p => (chosen (f t p.1) p.2).sound) ?_
  intro s hs t ht
  unfold f
  rw [join_marks,mid_batch hd M N hs ht]

theorem rate_cont (hr : Regular ρ) (ha : Flow d M N σ A) (hb : Flow d M N τ B)
    (hm : calibrated ρ M) (hn : calibrated ρ N) :
    ContinuousOn (fun t => rate d M N (A t) (B t)) segment := by
  exact continuousOn_const.mul
    (((series_continuous ha (hb.mark hr.avoid_safe hn)).sub
      (series_continuous ha (hb.mark hr.avoid_safe hm))).add
      ((series_continuous hb (ha.mark hr.avoid_safe hn)).sub
      (series_continuous hb (ha.mark hr.avoid_safe hm))))

theorem first_cont (hr : Regular ρ) (ha : Flow d M N σ A) (hm : calibrated ρ M)
    (hn : calibrated ρ N) : ContinuousOn (fun t => firstMark d M N (A t)) segment :=
  continuousOn_const.mul ((series_continuous ha (ha.mark hr.avoid_safe hn)).sub
    (series_continuous ha (ha.mark hr.avoid_safe hm)))

theorem second_cont (hr : Regular ρ) (ha : Flow d M N σ A) (hm : calibrated ρ M)
    (hn : calibrated ρ N) : ContinuousOn (fun t => secondMark d M N (A t)) segment :=
  continuousOn_const.mul ((rate_cont hr ha (ha.mark hr.avoid_safe hn) hm hn).sub
    (rate_cont hr ha (ha.mark hr.avoid_safe hm) hm hn))

theorem endpoint (M N : ChannelLaw) : along M N 1 = N := by
  rw [along_eq M N (by simp)]
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix]

theorem compare {r k : ℝ} (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M)
    (hn : calibrated ρ N) (h : r ∈ Set.Ioc (0:ℝ) 1)
    (hz : (∫ t in (0:ℝ)..1, line r k t*t) = 0) :
    fee (batch d N) (batch d N) - fee (batch d M) (batch d M) - firstMark d M N (batch d M) ≤
      (∫ t in (0:ℝ)..1, line r k t)*secondMark d M N (batch d M) +
        (1-r)*(firstMark d M N (batch d N)-firstMark d M N (batch d M)) := by
  have ha := flow hd hr hm hn
  have he := tangent (poisson_gram hd hr hm hn) (second_cont hr ha hm hn) h hz
    (series_continuous ha ha) (first_cont hr ha hm hn) (fun _ => first_mark ha)
    (fun _ => second_mark ha hr hm hn)
  rw [along_zero,endpoint] at he
  have h₀ := fee_offset (hm.batch_law d) (hm.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  have h₁ := fee_offset (hn.batch_law d) (hn.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  linarith only [he,h₀,h₁]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.compare
