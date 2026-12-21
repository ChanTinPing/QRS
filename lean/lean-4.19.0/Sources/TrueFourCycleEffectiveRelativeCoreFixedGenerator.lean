module

public import TrueFourCycleEffectiveRelativeCoreRowSum
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDuhamel
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

theorem effective_core_fixed_signed_generator_error {T : Type*} (row : Finset T)
    (w u v : T→ℝ) {h δ x : ℝ} (hh : 0<h) (hδ : 0≤δ) (hx : 0≤x)
    (hRow : (row.card:ℝ)≤2*h)
    (hW : ∀ a∈row,|w a-h⁻¹|≤δ/h)
    (hU : ∀ a∈row,|u a|≤x) (hV : ∀ a∈row,|v a|≤x) :
    |(∑ a∈row,w a*(u a+v a))-(∑ a∈row,h⁻¹*(u a+v a))|≤4*δ*x := by
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s:=row) (g:=fun _=>(δ/h)*(2*x)) (fun a ha=>by
    change |(w a-h⁻¹)*(u a+v a)|≤(δ/h)*(2*x)
    rw [abs_mul]
    apply mul_le_mul (hW a ha) _ (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith [hU a ha,hV a ha]))
  refine h.trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hRow (by positivity)).trans_eq ?_
  field_simp [hh.ne']; ring

theorem effective_core_zero_initial_fixed_duhamel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : V→L[ℝ] V) (z F : ℝ→V) {S P E : ℝ}
    (hS : 0≤S) (hP : 0≤P) (hE : 0≤E)
    (hZ : ContinuousOn z (Icc 0 S)) (hF : ContinuousOn F (Icc 0 S))
    (h0 : z 0=0)
    (hDeriv : ∀ s∈Ioo 0 S,HasDerivAt z (A (z s)+F s) s)
    (hOp : ∀ s∈Icc 0 S,‖NormedSpace.exp ℝ (s • A)‖≤P)
    (hErr : ∀ s∈Icc 0 S,‖F s‖≤E) :
    ‖z S‖≤P*S*E := by
  have h := degree_gate_signed_duhamel_residual A z (fun _=>0) (fun _=>0) F S P E
    hS hP hE hZ continuous_const.continuousOn hF h0
    (fun s hs=>by simpa only [add_zero] using hDeriv s hs)
    (fun s _=>by simpa only [map_zero,add_zero] using hasDerivAt_const s (0:V))
    hOp hErr
  simpa only [sub_zero] using h

#print axioms effective_core_zero_initial_fixed_duhamel
#print axioms effective_core_fixed_signed_generator_error
end
end JSP960.TrueFourCycle

