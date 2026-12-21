module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedThird
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_row_residual {T : Type*} (A : Finset T)
    (b l r u v w err : T→ℝ) (h Z Y B D K : ℝ) (hh : 0<h) (hZ : 0≤Z) (_hY : 0≤Y)
    (hB : 0≤B) (hl : ∀ q∈A,|l q|≤Z) (hr : ∀ q∈A,|r q|≤Z)
    (hu : ∀ q∈A,|u q|≤Y) (hv : ∀ q∈A,|v q|≤Y) (hw : ∀ q∈A,|w q|≤Y)
    (hb : ∀ q∈A,|b q|≤B) (hdev : ∑ q∈A,|b q-1|≤D)
    (herr : ∑ q∈A,|err q|≤K) :
    |((∑ q∈A,((b q-1)*(l q+r q)+b q*(u q+v q+w q)+err q))/h)| ≤
      ((2*Z)*D+(3*Y)*B*(A.card:ℝ)+K)/h := by
  rw [abs_div,abs_of_nonneg hh.le]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hq (q : T) (hq : q∈A) :
      |(b q-1)*(l q+r q)+b q*(u q+v q+w q)+err q| ≤
      (2*Z)*|b q-1|+(3*Y)*B+|err q| := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have h₁ : |l q+r q|≤2*Z := (abs_add_le _ _).trans ((add_le_add (hl q hq) (hr q hq)).trans_eq (by ring))
    have h₂ : |u q+v q+w q|≤3*Y := (abs_add_le _ _).trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add (hu q hq) (hv q hq))) (hw q hq)).trans_eq (by ring))
    rw [abs_mul,abs_mul]
    exact add_le_add_right (add_le_add
      ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_eq (mul_comm _ _))
      ((mul_le_mul (hb q hq) h₂ (abs_nonneg _) hB).trans_eq (mul_comm _ _))) _
  refine (sum_le_sum hq).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have hD := mul_le_mul_of_nonneg_left hdev (show 0≤2*Z by positivity)
  linarith only [hD,herr,show (A.card:ℝ)*(3*Y*B)=3*Y*B*(A.card:ℝ) by ring]

theorem degree_gate_signed_gate_total_dev {T : Type*} (A : Finset T) (w v : T→ℝ)
    (D E : ℝ) (hw : ∀ q∈A,w q∈Set.Icc (0:ℝ) 1)
    (hv : ∀ q∈A,|v q-1|≤D) (hcut : ∑ q∈A,(1-w q)≤E) :
    ∑ q∈A,|w q*v q-1|≤(A.card:ℝ)*D+E := by
  have hq (q : T) (hq : q∈A) : |w q*v q-1|≤D+(1-w q) := by
    rw [show w q*v q-1=w q*(v q-1)+(w q-1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (hw q hq).1,abs_of_nonpos (sub_nonpos.mpr (hw q hq).2),neg_sub]
    exact add_le_add_right ((mul_le_of_le_one_left (abs_nonneg _) (hw q hq).2).trans (hv q hq)) _
  refine (sum_le_sum hq).trans ?_
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using (add_le_add_left hcut ((A.card:ℝ)*D))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
