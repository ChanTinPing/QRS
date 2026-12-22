module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstKernel
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set MeasureTheory intervalIntegral NormedSpace JSP960.BookJointSurvival
open Finset
open scoped Classical Interval BigOperators
noncomputable section

theorem degree_gate_signed_parent_numeric {Q : Type*} (A : Finset Q) (l k : Q→ℝ)
    (h s D w : ℝ) (hh : 0<h) (hs : 0≤s) (hw : |w|≤1)
    (hC : |((A.card:ℝ)/h)-1|≤D) (hk : ∀ q∈A,0≤k q) (hK : ∑ q∈A,k q≤3)
    (hExact : (∑ q∈A,l q)=2*(((A.card:ℝ)-1)*w+(∑ q∈A,k q))) :
    |(∑ q∈A,(s/h)*l q)-2*s*w|≤2*s*(D+4/h) := by
  have hK₀ : 0≤∑ q∈A,k q := sum_nonneg hk
  have hK₁ : |(∑ q∈A,k q)/h|≤3/h := by
    rw [abs_of_nonneg (div_nonneg hK₀ hh.le)]
    exact div_le_div_of_nonneg_right hK hh.le
  have hc : |((A.card:ℝ)/h)-1-1/h|≤D+1/h :=
    (abs_sub _ _).trans (add_le_add hC (by rw [abs_of_nonneg (by positivity)]))
  have hEq : (s/h)*(∑ q∈A,l q)-2*s*w =
      (2*s)*((((A.card:ℝ)/h)-1-1/h)*w+(∑ q∈A,k q)/h) := by rw [hExact]; ring
  rw [←mul_sum,hEq,abs_mul,abs_of_nonneg (by positivity : 0≤2*s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : |(((A.card:ℝ)/h)-1-1/h)*w|≤D+1/h := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hc
  exact ((abs_add_le _ _).trans (add_le_add hb hK₁)).trans_eq (by ring)

theorem degree_gate_signed_first_forced_kernel {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (A : V→L[ℝ] V) (w : V) (Z E : ℝ→V)
    (h S B ε : ℝ) (hS : 0≤S) (hB : 0≤B)
    (hZ : ContinuousOn Z (Icc 0 S)) (hE : ContinuousOn E (Icc 0 S)) (hZ0 : Z 0=0)
    (hDer : ∀ t∈Ioo 0 S,HasDerivAt Z ((-A) (Z t)+(A w+((2/h)*(t-1)) • w)+E t) t)
    (hNorm : ∀ t∈Icc 0 S,‖E t‖≤ε)
    (hOp : ∀ t∈Icc 0 S,‖exp ((-t) • A)‖≤B) :
    ‖Z S-degreeGateSignedFirstKernel A h S w‖≤B*S*ε := by
  let H : ℝ→V→L[ℝ] V := fun u=>exp ((-(S-u)) • A)
  let F : ℝ→V := fun u=>A w+((2/h)*(u-1)) • w
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hH : Continuous H := exp_continuous.comp ((continuous_const.sub continuous_id).neg.smul continuous_const)
  have hF : Continuous F := continuous_const.add (((continuous_const.mul (continuous_id.sub continuous_const))).smul continuous_const)
  have hI₁ : IntervalIntegrable (fun u=>H u (F u)) volume 0 S := (hH.clm_apply hF).intervalIntegrable 0 S
  have hI₂ : IntervalIntegrable (fun u=>H u (E u)) volume 0 S :=
    (hH.continuousOn.clm_apply hE).intervalIntegrable_of_Icc hS
  have hI : IntervalIntegrable (fun u=>(exp ((S-u) • (-A))) (F u+E u)) volume 0 S := by
    simpa only [map_add,smul_neg,←neg_smul,H] using hI₁.add hI₂
  have hD (t : ℝ) (ht : t∈Ioo 0 S) : HasDerivAt Z ((-A) (Z t)+(F t+E t)) t := by
    simpa only [F,add_assoc] using hDer t ht
  have hSol := vector_duhamel_identity_interior (-A) Z (fun t=>F t+E t) S hS hZ hD hI
  rw [hZ0,map_zero,zero_add] at hSol
  simp only [smul_neg,←neg_smul,map_add] at hSol
  change Z S=(∫ u in (0:ℝ)..S,H u (F u)+H u (E u)) at hSol
  rw [intervalIntegral.integral_add hI₁ hI₂] at hSol
  change ‖Z S-(∫ u in (0:ℝ)..S,H u (F u))‖≤_
  rw [hSol,add_sub_cancel_left]
  have hb (u : ℝ) (hu : u∈Ι (0:ℝ) S) : ‖H u (E u)‖≤B*ε := by
    have hu' : u∈Icc 0 S := by simpa only [uIcc_of_le hS] using uIoc_subset_uIcc hu
    have huS : S-u∈Icc 0 S := ⟨by linarith [hu'.2],by linarith [hu'.1]⟩
    exact ((H u).le_opNorm (E u)).trans (mul_le_mul (hOp _ huS) (hNorm _ hu') (norm_nonneg _) hB)
  have Hbound := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_nonneg hS] at Hbound
  exact Hbound.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
