module

public import SATDotRayWord
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law poissonMass)
open Observation
set_option maxHeartbeats 1800000
variable {ρ : Law} {M N A B C : ChannelLaw} {d : ℝ}

theorem batch_reads (hr : Regular ρ) (hm : calibrated ρ M) (N : ChannelLaw)
    (ha : Live A) (hd : 0 ≤ d) (hu : Live (batch d A)) (s t : ℕ) :
    HasSum (fun r => poissonMass d r * propagated M N (stepLaw A r) s t)
      (propagated M N (batch d A) s t) := by
  obtain ⟨_,_,_,h⟩ := hu
  rw [merge_delta _ _ _ h]
  have he := poisson_sum d (stepLaw A) (compact_int (shiftCont (deltaF M N) s t))
  rw [max_eq_left hd] at he
  apply he.congr_fun
  intro r
  obtain ⟨_,_,_,hx⟩ := step_live hr hm ha r
  rw [merge_delta _ _ _ hx]

theorem off_test (hr : Regular ρ) (hm : calibrated ρ M) (N : ChannelLaw)
    (ha : Live A) (hb : Live B) (hd : 0 ≤ d)
    (hu : Live (batch d A)) (hv : Live (batch d B)) (n : ℕ) (g : Profile) :
    HasSum (fun r => poissonMass d r * test n (off M N (stepLaw A r) (stepLaw B r)) g)
      (test n (off M N (batch d A) (batch d B)) g) := by
  have he (i j : ℕ) := ((batch_reads hr hm N ha hd hu (i+2) j).sub
      (batch_reads hr hm N hb hd hv (i+2) j)).mul_left (coeff i)
  apply (hasSum_sum (s:=range n) fun i _ => hasSum_sum (s:=range n)
    fun j _ => (he i j).mul_right (g (i+2) j)).congr_fun
  intro r
  rw [test,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold off
  ring

theorem off_batch (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) (hb : Live B) (hd : 0 ≤ d)
    (hu : Live (batch d A)) (hv : Live (batch d B)) (n : ℕ) {e : ℝ}
    (he : 0 ≤ e) (hf : charge n (off M N A B) ≤ e^2) :
    charge n (off M N (batch d A) (batch d B)) ≤ (d * e)^2 := by
  let g := off M N (batch d A) (batch d B)
  apply via_test
  apply hasSum_le _ (off_test hr hm N ha hb hd hu hv n g)
    (((ER.mass_mean hd).mul_right e).mul_right (Real.sqrt (charge n g)))
  intro r
  apply (mul_le_mul_of_nonneg_left (tester n _ g _ (by positivity)
    (off_word hr hm hn ha hb n he hf r)) (ER.mass_nonneg hd r)).trans
  exact le_of_eq (by ring)

theorem real_substitution (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (lm : light M) (ln : light N) (ha : Live A) (hb : Live B) (hc : Live C)
    (hu : Live (batch d A)) (hv : Live (batch d B))
    (hd : 0 ≤ d) (hupp : d ≤ 6.40018)
    (h₁ : gap A B 0.00000098201) (h₂ : gap (batch d B) C 0.000000073) :
    Q M N (batch d A) ≤ Q M N C + 0.0002 * P M N (pureArm M) (pureArm M) +
      2 * 0.0000152^2 / 0.0002 := by
  have hh : diff M N (batch d A) C ≤ 0.0000152^2 := by
    refine le_of_tendsto' (diff_lim hr hm hn hu hc) ?_
    intro n
    have hi := off_batch hr hm hn ha hb hd hu hv n (by norm_num)
      (off_near M N A B lm ln ha hb h₁ n)
    have hj := off_near M N _ C lm ln hv hc h₂ n
    refine (off_pair _ _ _ _ _ n (by positivity) (by norm_num) hi hj).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hupp]
  exact (real_comparison hr hm hn hu hc).trans (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by norm_num)))

#print axioms real_substitution
end Response.SAT.Reflection.Ray
