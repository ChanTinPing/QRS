module

public import SATDotMomentSeries
public import SATDotMomentLimits
@[expose] public section

/-! One simultaneous price for all retained posterior monomials.
The old and posterior exponents come from positive coefficients of the
same physical square-root Gram, not from independently selected laws. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Set MeasureTheory Finset Real
open Response.SAT Response.ER

def postCoeff (s : ℕ) : ℝ := halfCoeff (s+1)-halfCoeff (s+2)
def jointCoeff (s t : ℕ) : ℝ := postCoeff s*halfCoeff t

theorem postCoeff_nn (s : ℕ) : 0≤postCoeff s := by
  have hm := (halfCoeff_mem (s+1)).1
  have hd : 0<2*(((s+1:ℕ):ℝ)+1) := by positivity
  have h : (2*((s+1:ℕ):ℝ)+1)/(2*(((s+1:ℕ):ℝ)+1))≤1 :=
    (div_le_one hd).2 (by linarith)
  unfold postCoeff
  change 0≤halfCoeff (s+1)-halfCoeff ((s+1)+1)
  rw [halfCoeff]
  exact sub_nonneg.mpr (mul_le_of_le_one_right hm h)

theorem posterior_coeff_series {z : ℝ} (hz : z∈Ico (0:ℝ) 1) :
    HasSum (fun s : ℕ=>postCoeff s*z^(s+2)) ((1-√(1-z))^2/2) := by
  let A := (√(1-z))⁻¹
  let f := fun j : ℕ=>halfCoeff j*z^j
  have h : HasSum f A := inverse_root_series hz
  have ha := (hasSum_nat_add_iff' 1).mpr h
  have hb := (hasSum_nat_add_iff' 2).mpr h
  have ha' : HasSum (fun s : ℕ=>f (s+1)) (A-1) := by
    simpa only [sum_range_one,f,halfCoeff,pow_zero,mul_one] using ha
  have hb' : HasSum (fun s : ℕ=>f (s+2)) (A-(1+z/2)) := by
    convert hb using 1
    unfold f
    rw [sum_range_succ,sum_range_one]
    norm_num [halfCoeff]
    ring
  have hr := (ha'.mul_left z).sub hb'
  have he (s : ℕ) : z*f (s+1)-f (s+2)=postCoeff s*z^(s+2) := by
    unfold f postCoeff
    rw [show s+2=s+1+1 by omega,pow_succ]
    ring
  simp only [he] at hr
  have hR : 0<√(1-z) := sqrt_pos.mpr (sub_pos.mpr hz.2)
  have hS := sq_sqrt (sub_nonneg.mpr hz.2.le)
  have hT : (1-z)*A=√(1-z) := by
    unfold A
    nth_rw 1 [← hS]
    rw [pow_two,mul_assoc,mul_inv_cancel₀ hR.ne',mul_one]
  convert hr using 1
  nlinarith only [hS,hT]

theorem posterior_coeff_prefix {z : ℝ} (hz : z∈Icc (0:ℝ) 1) (S : ℕ) :
    (∑ s∈range S,postCoeff s*z^(s+2))≤(1-√(1-z))^2/2 := by
  rcases hz.2.eq_or_lt with h|h
  · subst z
    have hT : (∑ s∈range S,postCoeff s)=halfCoeff 1-halfCoeff (S+1) := by
      induction S with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih]
        unfold postCoeff
        ring
    simpa only [one_pow,mul_one,sub_self,sqrt_zero,sub_zero,one_pow,hT] using
      (show halfCoeff 1-halfCoeff (S+1)≤(1:ℝ)/2 from by
        have hnn := (halfCoeff_mem (S+1)).1
        have h1 : halfCoeff 1=(1:ℝ)/2 := by norm_num [halfCoeff]
        linarith only [hnn,h1])
  · have hz' := posterior_coeff_series ⟨hz.1,h⟩
    rw [← hz'.tsum_eq]
    exact hz'.summable.sum_le_tsum (range S) (fun s _=>
      mul_nonneg (postCoeff_nn s) (pow_nonneg hz.1 _))

set_option maxHeartbeats 600000 in
theorem kernel_joint_prefix (u v : Input) (hp : u.1.val*v.1.val<1) (S T : ℕ) :
    (∑ s∈range S, ∑ t∈range T,jointCoeff s t*
      ((u.2.val*v.2.val)^(s+2)*(u.1.val*v.1.val)^t))≤kernel u v := by
  let x := u.1.val*v.1.val
  let p := u.2.val*v.2.val
  have hx : x∈Ico (0:ℝ) 1 := ⟨mul_nonneg u.1.property.1 v.1.property.1,hp⟩
  have hp' : p∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg u.2.property.1 v.2.property.1,
      (mul_le_of_le_one_left v.2.property.1 u.2.property.2).trans v.2.property.2⟩
  have hL := posterior_coeff_prefix hp' S
  have hS := inverse_root_series hx
  have hR : (∑ t∈range T,halfCoeff t*x^t)≤(√(1-x))⁻¹ := by
    rw [← hS.tsum_eq]
    exact hS.summable.sum_le_tsum (range T) (fun t _=>
      mul_nonneg (halfCoeff_mem t).1 (pow_nonneg hx.1 _))
  have hX : 0≤∑ t∈range T,halfCoeff t*x^t :=
    sum_nonneg fun t _=>mul_nonneg (halfCoeff_mem t).1 (pow_nonneg hx.1 _)
  have hN : 0≤(1-√(1-p))^2/2 := by positivity
  have h := mul_le_mul hL hR hX hN
  have he :
      (∑ s∈range S,postCoeff s*p^(s+2))*(∑ t∈range T,halfCoeff t*x^t) =
        ∑ s∈range S, ∑ t∈range T,jointCoeff s t*(p^(s+2)*x^t) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    unfold jointCoeff
    ring
  rw [he] at h
  change _ ≤ _
  exact h.trans_eq (by unfold kernel rootPrice avoid stay x p; rw [mul_inv]; ring)


def jointPolynomial (S T : ℕ) (u v : Input) : ℝ :=
  ∑ s∈range S, ∑ t∈range T,jointCoeff s t*
      ((u.2.val*v.2.val)^(s+2)*(u.1.val*v.1.val)^t)

theorem physical_joint_polynomial (ν : ChannelLaw) (S T : ℕ) :
    (∫ w : Input×Input, jointPolynomial S T w.1 w.2 ∂coupled ν ν) =
      ∑ s∈range S, ∑ t∈range T,jointCoeff s t*(mixed ν (s+2) t)^2 := by
  let f (s t : ℕ) (w : Input) := w.2.val^(s+2)*w.1.val^t
  have hc (s t : ℕ) : Continuous (f s t) := by unfold f; fun_prop
  have he (w : Input×Input) : jointPolynomial S T w.1 w.2 =
      ∑ s∈range S, ∑ t∈range T,jointCoeff s t*(f s t w.1*f s t w.2) := by
    unfold jointPolynomial f
    apply sum_congr rfl
    intro _ _
    apply sum_congr rfl
    intro _ _
    rw [mul_pow,mul_pow]
    ring
  have hi (s t : ℕ) :
      Integrable (fun w : Input×Input=>jointCoeff s t*(f s t w.1*f s t w.2)) (coupled ν ν) :=
    (compact_int (((hc s t).comp continuous_fst).mul ((hc s t).comp continuous_snd))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro s _
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro t _
      rw [integral_const_mul]
      change jointCoeff s t * (∫ w, f s t w.1*f s t w.2 ∂coupled ν ν) =
        jointCoeff s t*(mixed ν (s+2) t)^2
      rw [coupled,integral_prod_mul,pow_two]
      rfl
    · exact fun t _=>hi s t
  · exact fun s _=>integrable_finsetSum _ (fun t _=>hi s t)

theorem joint_gram_budget {ν : ChannelLaw} {ρ : Law}
    (hr : Regular ρ) (hcal : Calibrated ρ ν) (S T : ℕ) :
    ∑ s∈range S, ∑ t∈range T, jointCoeff s t*(mixed ν (s+2) t)^2≤gramDiagonal ν := by
  let C := pairLaw ν
  have hcal' : Calibrated (sourceLaw ρ) C := hcal.push hcal avoid_cont avoid_affine
  have hp : ∀ᵐ u ∂C.toMeasure, 0<u.1.val :=
    (hcal'.safe hr.avoid_safe).1
  have hm := (pair_cont avoid_cont).measurable
  have hI : Integrable (fun u : Input=>rootPrice u.1) C.toMeasure := by
    apply (integrable_map_measure root_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
    rw [hcal'.fst]
    exact root_integrable hr
  have hEm : Measurable exactRead := by unfold exactRead rootPrice; fun_prop
  have hE : Integrable exactRead C.toMeasure :=
    hI.mono' hEm.aestronglyMeasurable (ae_of_all _ exactRead_bound)
  have hK : Integrable (fun w : Input×Input=>kernel w.1 w.2) (coupled ν ν) := by
    have h := (integrable_map_measure hEm.aestronglyMeasurable hm.aemeasurable).mp hE
    exact h
  have hP : Integrable (fun w : Input×Input=>jointPolynomial S T w.1 w.2) (coupled ν ν) := by
    apply compact_int
    unfold jointPolynomial
    fun_prop
  have hp' : ∀ᵐ w∂coupled ν ν, 0<(pairWith avoid w).1.val :=
    ae_of_ae_map hm.aemeasurable hp
  have hcomp : (fun w : Input×Input=>jointPolynomial S T w.1 w.2)
      ≤ᵐ[coupled ν ν] (fun w=>kernel w.1 w.2) := by
    filter_upwards [hp'] with w hw
    exact kernel_joint_prefix w.1 w.2 (by
      change 0<1-w.1.1.val*w.2.1.val at hw
      linarith only [hw]) S T
  rw [←physical_joint_polynomial ν S T,read_diagonal]
  exact integral_mono_ae hP hK hcomp

#print axioms physical_joint_polynomial
#print axioms joint_gram_budget
#print axioms posterior_coeff_prefix
#print axioms kernel_joint_prefix
end Response.SATSign.DotMoment
