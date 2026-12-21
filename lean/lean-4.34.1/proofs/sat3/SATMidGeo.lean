module

public import Response.SAT.Four
@[expose] public section

/-! The full-end geometric comparison down to a ratio of 0.7335.
The short extension of the interval uses three more logarithmic terms
and a quadratic correction at the left endpoint. -/

noncomputable section
namespace Response.SAT.Shape.Mid
open Real Set
set_option maxHeartbeats 4000000

def poly7 (x : ℝ) := poly x+x^5/5+x^6/6+x^7/7
def lower7 (x : ℝ) := poly7 x+x^8/6

theorem poly7_deriv (x : ℝ) :
    HasDerivAt poly7 (1+x+x^2+x^3+x^4+x^5+x^6) x := by
  convert (((poly_deriv x).add ((hasDerivAt_pow 5 x).div_const 5)).add
    ((hasDerivAt_pow 6 x).div_const 6)).add ((hasDerivAt_pow 7 x).div_const 7) using 1
  · rfl
  norm_num

theorem log_bounds7 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/4)) :
    -lower7 x ≤ log (1-x) ∧ log (1-x) ≤ -poly7 x := by
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/4)) :
      HasDerivAt (fun s => log (1-s)) (-1/(1-t)) t :=
    ((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2])
  have hl (t : ℝ) : HasDerivAt lower7 ((1+t+t^2+t^3+t^4+t^5+t^6)+4*t^7/3) t := by
    convert (poly7_deriv t).add ((hasDerivAt_pow 8 t).div_const 6) using 1
    · rfl
    norm_num
    ring
  have h₁ := increasing (fun t ht => (he t ht).add (hl t)) (fun t ht => by
    have hp : 0 < 1-t := by linarith [ht.2]
    field_simp
    nlinarith only [mul_nonneg (show 0 ≤ 1-4*t by linarith [ht.2]) (pow_nonneg ht.1 7)]) hx
  have h₂ := increasing (fun t ht => ((he t ht).add (poly7_deriv t)).neg) (fun t ht => by
    have hp : 0 < 1-t := by linarith [ht.2]
    field_simp
    nlinarith only [pow_nonneg ht.1 7]) hx
  simp only [Pi.add_apply,Pi.neg_apply,sub_zero,log_one,zero_add,
    show lower7 0 = 0 by norm_num [lower7,poly7,poly],show poly7 0 = 0 by norm_num [poly7,poly]] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

def minor (p : ℝ) :=
  let u := 1-p
  u^2*(1-0.17*p)*(1.38629436+(1-4*u)+(1-4*u)^2/5) -
    3.51*p^2*(1+p)*(0.693147181-poly7 (u/2)) +
    3.17*p*(1+p+p^2)*(1.098612288-lower7 (u-u^2/3)) -
    (1+p)*(1+p^2)*(1.386294362-poly7 (u/2)-poly7 (u-u^2/2))

theorem minor_nonneg {p : ℝ} (hp : p ∈ Icc (0.7335:ℝ) 0.77) :
    0 ≤ minor p := by
  let x := p-0.7335
  let y := 0.77-p
  have hx : 0 ≤ x := sub_nonneg.mpr hp.1
  have hy : 0 ≤ y := sub_nonneg.mpr hp.2
  have he : minor p =
      (19600425154504399152939520388830377551239536181148727018977392327/1605264998400000000000000000000000000000000000000000000000000000000000)*x^0 +
      (61362268763945710415319275511063186131113780909172469032064354943/1805923123200000000000000000000000000000000000000000000000000000000)*x^1 +
      (170468914748768094765348319080510021870159748120749699849923441/1203948748800000000000000000000000000000000000000000000000000000)*x^1*y +
      (263996152732750764808659804409655019588157932822233032790101/200658124800000000000000000000000000000000000000000000000000)*x^3 +
      (4282455519078938202394789293469120404519531678198192241/1791590400000000000000000000000000000000000000000000000)*x^4 +
      (2949346301648402691991943451393376054738264044879517/5374771200000000000000000000000000000000000000000000)*x^4*y +
      (5321682617627433933572508810910447095413956703/99532800000000000000000000000000000000000000000)*x^6 +
      (443697107182458791971830348467021101019460611/4702924800000000000000000000000000000000000000)*x^7 +
      (207986272810341218494072403948911120187267/671846400000000000000000000000000000000000)*x^7*y +
      (434438513933430596271680307507742927951/1567641600000000000000000000000000000000)*x^8*y +
      (4720587093024975256592530254730036123/7054387200000000000000000000000000000)*x^10 +
      (2781928575031870920521049195500339/3527193600000000000000000000000000)*x^11 +
      (100398623309756009379083062583/220449600000000000000000000000)*x^11*y +
      (567702309231897909749709791/440899200000000000000000000)*x^12*y +
      (113373285012876485804593/110224800000000000000000)*x^13*y +
      (9928520021621531467/22044960000000000000)*x^14*y +
      (1655455516188137/13778100000000000)*x^15*y +
      (2165349875663/110224800000000)*x^16*y +
      (7282441/3936600000)*x^17*y +
      (317/3936600)*x^18*y
      := by
    unfold minor lower7 poly7 poly x y
    ring
  rw [he]
  positivity

theorem terms7 {p : ℝ} (hp : p ∈ Ico (0.7335:ℝ) 1) :
    1.38629436+(1-4*(1-p))+(1-4*(1-p))^2/5 ≤ -log (1-p) ∧
    log (1+p) ≤ 0.693147181-poly7 ((1-p)/2) ∧
    1.098612288-lower7 ((1-p)-(1-p)^2/3) ≤ log (1+p+p^2) ∧
    log ((1+p)*(1+p^2)) ≤ 1.386294362-poly7 ((1-p)/2)-poly7 ((1-p)-(1-p)^2/2) := by
  have hl := hp.1
  have hu := hp.2
  have h : 0 < 1-p := sub_pos.mpr hu
  have hx : 0 ≤ p := by linarith
  have h₂ := (log_bounds7 (x := (1-p)/2) ⟨by linarith,by linarith⟩).2
  have h₃ := (log_bounds7 (x := (1-p)-(1-p)^2/3) ⟨by nlinarith,by nlinarith⟩).1
  have h₄ := (log_bounds7 (x := (1-p)-(1-p)^2/2) ⟨by nlinarith,by nlinarith⟩).2
  have he : log (1+p) = log 2 + log (1-(1-p)/2) := by
    rw [← log_mul (by norm_num) (by linarith)]
    congr 1; ring
  have hf : log (1+p+p^2) = log 3 + log (1-((1-p)-(1-p)^2/3)) := by
    rw [← log_mul (by norm_num) (by nlinarith)]
    congr 1; ring
  have hg : log (1+p^2) = log 2 + log (1-((1-p)-(1-p)^2/2)) := by
    rw [← log_mul (by norm_num) (by nlinarith)]
    congr 1; ring
  have hh : log (2*(2*(1-p))) ≤ 4*(1-p)-1-(1-4*(1-p))^2/5 := by
    let z := 2*(2*(1-p))
    have hz : 0 < z := by unfold z; positivity
    have hu' : z ≤ 1.5 := by unfold z; linarith
    let a := (z+1)/2
    have ha : 0 < a := by unfold a; positivity
    have hd := log_le_sub_one_of_pos (div_pos hz ha)
    rw [log_div hz.ne' ha.ne'] at hd
    refine (show log z ≤ a-1+(z/a-1) by linarith [log_le_sub_one_of_pos ha]).trans ?_
    rw [show 4*(1-p) = z by unfold z; ring]
    field_simp
    unfold a
    linarith only [mul_nonneg (sq_nonneg (1-z)) (sub_nonneg.mpr hu')]
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) h.ne'] at hh
  rw [log_mul (by positivity : 1+p ≠ 0) (by positivity : 1+p^2 ≠ 0)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [log_two_gt_d9,hh]
  · linarith only [he,h₂,log_two_lt_d9]
  · linarith only [hf,h₃,log_three_gt_d9]
  linarith only [he,hg,h₂,h₄,log_two_lt_d9]

theorem total_ge_zero {p : ℝ} (hp : p ∈ Ico (0.7335:ℝ) 1) :
    0 ≤ total p := by
  rcases le_total 0.77 p with hm|hm
  · exact total_nonneg ⟨hm,hp.2⟩
  have hx : 0 < p := by linarith [hp.1]
  have hy : 0 < 1-p := sub_pos.mpr hp.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := terms7 hp
  have h := minor_nonneg ⟨hp.1,hm⟩
  have he : 0 ≤ (1-p)^2*(1-0.17*p)*(-log (1-p)) -
      3.51*p^2*(1+p)*log (1+p) + 3.17*p*(1+p+p^2)*log (1+p+p^2) -
      (1+p)*(1+p^2)*log ((1+p)*(1+p^2)) := by
    refine h.trans (sub_le_sub (add_le_add (sub_le_sub ?_ ?_) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg _) (by linarith [hp.2]))
    · exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    · exact mul_le_mul_of_nonneg_left h₃ (by positivity)
    exact mul_le_mul_of_nonneg_left h₄ (by positivity)
  have ht : p^4*total p = (1-p)*((1-p)^2*(1-0.17*p)*(-log (1-p)) -
      3.51*p^2*(1+p)*log (1+p) + 3.17*p*(1+p+p^2)*log (1+p+p^2) -
      (1+p)*(1+p^2)*log ((1+p)*(1+p^2))) := by
    unfold total part
    rw [show 1-p^4 = (1-p)*((1+p)*(1+p^2)) by ring,
      show 1-p^3 = (1-p)*(1+p+p^2) by ring, show 1-p^2 = (1-p)*(1+p) by ring,
      log_mul hy.ne' (by positivity), log_mul hy.ne' (by positivity), log_mul hy.ne' (by positivity)]
    field_simp
    ring
  exact nonneg_of_mul_nonneg_right (ht.symm ▸ mul_nonneg hy.le he : 0 ≤ p^4*total p)
    (by positivity)

end Response.SAT.Shape.Mid
