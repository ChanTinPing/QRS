module

public import Response.SAT.Blocks
public import Response.SAT.Matrix
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ : Law} {M N U : ChannelLaw} {d a b r θ η : ℝ}

theorem weighted_integral {J D H : ℝ → ℝ} (hH : ContinuousOn H unit)
    (hJ : ContinuousOn J unit) (hD : ContinuousOn D unit)
    (h₁ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt J (D t) t)
    (h₂ : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt D (H t) t) :
    (∫ t in (0:ℝ)..1, (1-t)*H t) = J 1-J 0-D 0 := by
  have hi : IntervalIntegrable (fun t => (1-t)*H t) volume 0 1 :=
    (show ContinuousOn (fun t => (1-t)*H t) unit by fun_prop).intervalIntegrable_of_Icc zero_le_one
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => J x + (1-x)*D x) ((1-t)*H t) t := by
    convert (h₁ t ht).add (((hasDerivAt_id' t).const_sub 1).mul (h₂ t ht)) using 1
    ring
  have hc : ContinuousOn (fun x => J x + (1-x)*D x) unit := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  ring

def changeMark (d : ℝ) (M N U : ChannelLaw) :=
  firstMark d M U (batch d N) - firstMark d M U (batch d M)

theorem clean {ι : Type} (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M)
    (hn : calibrated ρ N) {f : ι → ChannelLaw} (hf : ∀ i, calibrated ρ (f i))
    (i j : ι) (hi : f i = N) :
    (∫ t in (0:ℝ)..1, blocks d M N f t i j) = changeMark d M N (f j) := by
  have ha := flow hd hr hm hn
  let D := fun x => firstMark d M (f j) (batch d (along M N x))
  have hc : ContinuousOn D unit := continuousOn_const.mul
    ((series_continuous ha (ha.mark hr.avoid_safe (hf j))).sub
      (series_continuous ha (ha.mark hr.avoid_safe hm)))
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt D (blocks d M N f t i j) t := by
    rw [(poisson_blocks hd hr hm hn hf).symm _ (Ioo_subset_Icc_self ht),blocks,hi]
    exact ((series_deriv ha (ha.mark hr.avoid_safe (hf j)) ht).sub
      (series_deriv ha (ha.mark hr.avoid_safe hm) ht)).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc he
    ((blocks_cont hd hr hm hn hf i j).intervalIntegrable_of_Icc zero_le_one)]
  simp only [D,changeMark,endpoint,along_zero]

theorem Price.warning (h : Price a b r θ η) (s : ℝ)
    (hd : 0 ≤ d) (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hu : calibrated ρ U) :
    fee (batch d N) (batch d N) - fee (batch d M) (batch d M) - firstMark d M N (batch d M) +
      2*s*changeMark d M N U ≤
    a*secondMark d M N (batch d M) + b*changeMark d M N N +
      s^2/r*(θ*secondMark d M U (batch d M) + η*secondMark d M U (batch d N)) := by
  let f := fun i : Bool => if i then N else U
  have hf (i : Bool) : calibrated ρ (f i) := by unfold f; split <;> assumption
  have ha := flow hd hr hm hn
  have ht := h.matrix s (poisson_blocks hd hr hm hn hf) (blocks_cont hd hr hm hn hf) true false
  have hw := weighted_integral (blocks_cont hd hr hm hn hf true true) (series_continuous ha ha)
    (first_cont hr ha hm hn) (fun _ => first_mark ha) (fun _ => second_mark ha hr hm hn)
  rw [hw,clean hd hr hm hn hf true false rfl,clean hd hr hm hn hf true true rfl] at ht
  simp only [blocks,f,ite_true,Bool.false_eq_true,ite_false,endpoint,along_zero] at ht
  have h₀ := fee_offset (hm.batch_law d) (hm.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  have h₁ := fee_offset (hn.batch_law d) (hn.batch_law d) (hr.safe_arm d) (hr.safe_arm d)
  unfold secondMark
  unfold curvature at ht
  linarith only [ht,h₀,h₁]
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.Price.warning
