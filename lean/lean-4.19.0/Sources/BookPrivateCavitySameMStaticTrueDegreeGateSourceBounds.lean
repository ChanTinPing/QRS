module

public import BookPrivateCavitySameMStaticTrueDegreeGateAttenuation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_attenuation_mem_Icc (a : ℝ) (e : Edge) (t τ : Offer) (ha : 0≤a) (ha1 : a≤1) :
    degreeGateAttenuation a e t τ∈Set.Icc 0 1 := by
  unfold degreeGateAttenuation
  split_ifs <;> constructor <;> linarith

theorem degree_gate_attenuation_row_source (A : Finset Offer) (e : Edge) (τ : Offer) (a B : ℝ)
    (f : Offer→ℝ) (hB : 0≤B) (hf : ∀ t∈A, |f t|≤B) :
    |∑ t∈A.filter (fun q=>e∈q.edges),(degreeGateAttenuation a e t τ-1)*f t| ≤ 3*|a| * B := by
  let X := A.filter (fun q=>e∈q.edges)
  let Y := A.filter (fun q=>e∈q.edges ∧ degreeGateAttenuated e q τ)
  have hY : Y = X.filter (fun q=>degreeGateAttenuated e q τ) := by
    ext t
    simp [X,Y,and_assoc]
  have hEq :
      (∑ t∈X,(degreeGateAttenuation a e t τ-1)*f t) =
      ∑ t∈Y,(-a)*f t := by
    rw [hY,sum_filter (s:=X)]
    apply sum_congr rfl
    intro t _
    by_cases ht : degreeGateAttenuated e t τ <;> simp [degreeGateAttenuation,ht]
  change |∑ t∈X,(degreeGateAttenuation a e t τ-1)*f t|≤_
  rw [hEq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hC : (Y.card:ℝ)≤3 := by
    exact_mod_cast degree_gate_attenuation_row_card A e τ
  calc
    (∑ t∈Y,|(-a)*f t|) ≤ ∑ _t∈Y,|a| * B := by
      apply sum_le_sum
      intro t ht
      simpa only [abs_mul,abs_neg] using mul_le_mul_of_nonneg_left
        (hf t (mem_filter.mp ht).1) (abs_nonneg a)
    _ = (Y.card:ℝ)*(|a| * B) := by simp
    _ ≤ 3*|a| * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (mul_nonneg (abs_nonneg a) hB)

theorem degree_gate_attenuation_source_deriv (A : Finset Offer) (e : Edge) (τ : Offer)
    (f : Offer→ℝ) (a : ℝ) :
    HasDerivAt (fun a=>∑ t∈A.filter (fun q=>e∈q.edges),(degreeGateAttenuation a e t τ-1)*f t)
      (-∑ t∈A.filter (fun q=>e∈q.edges ∧ degreeGateAttenuated e q τ),f t) a := by
  have hF (b : ℝ) :
      (∑ t∈A.filter (fun q=>e∈q.edges),(degreeGateAttenuation b e t τ-1)*f t) =
      (-b)*(∑ t∈A.filter (fun q=>e∈q.edges ∧ degreeGateAttenuated e q τ),f t) := by
    rw [mul_sum]
    have hA : (A.filter (fun q=>e∈q.edges ∧ degreeGateAttenuated e q τ)) =
      ((A.filter (fun q=>e∈q.edges)).filter (fun q=>degreeGateAttenuated e q τ)) := by
      ext t
      simp [and_assoc]
    rw [hA,sum_filter (s:=A.filter (fun q=>e∈q.edges))]
    apply sum_congr rfl
    intro t _
    by_cases ht : degreeGateAttenuated e t τ <;> simp [degreeGateAttenuation,ht]
  simp only [funext hF]
  simpa only [neg_one_mul] using! ((hasDerivAt_id a).neg.mul_const
    (∑ t∈A.filter (fun q=>e∈q.edges ∧ degreeGateAttenuated e q τ),f t))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
