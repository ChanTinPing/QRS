module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedDenomCorrections
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_zero_first_candidate_error (v k x p y : ℝ) (D M N E : ℝ)
    (hD : 0≤D) (hK : 0≤k) (hv : |v-1|≤D)
    (hx : |x|≤M) (hp : |p|≤N) (hy : |y-p|≤E) :
    |v*(k-x-p)+x-k+y|≤D*k+(D*(M+N)+E) := by
  rw [show v*(k-x-p)+x-k+y=(v-1)*(k-x-p)+(y-p) by ring]
  have hT : |(v-1)*(k-x-p)|≤D*(k+M+N) := by
    rw [abs_mul]
    have hP : |k-x-p|≤k+M+N :=
      (abs_sub _ _).trans (add_le_add (((abs_sub _ _).trans
        (add_le_add_left hx _)).trans_eq (by rw [abs_of_nonneg hK])) hp)
    exact mul_le_mul hv hP (abs_nonneg _) hD
  exact ((abs_add_le _ _).trans (add_le_add hT hy)).trans_eq (by ring)

theorem degree_gate_zero_denom_delta (F : JSP960.BookPrivateCavity.SameM.DegreeEnergy.DegreeGateParameterJet)
    (a N ζ : ℝ) (hN : 0≤N) (_hζ : 0≤ζ) (h0 : F.v a≤1/2)
    (hV : |F.v a|≤ζ) (hD : |F.d a|≤N) :
    |F.d a-degreeGateLogDenomD F.v F.d a|≤2*N*ζ := by
  have hb : 0<1-F.v a := by linarith
  have hEq : F.d a-degreeGateLogDenomD F.v F.d a = -(F.d a/(1-F.v a))*F.v a := by
    unfold degreeGateLogDenomD
    field_simp [hb.ne']
    ring
  rw [hEq,abs_mul,abs_neg]
  exact mul_le_mul (JSP960.BookPrivateCavity.degree_gate_jet_denom_linear_bound _ N F a hN hD h0)
    hV (abs_nonneg _) (by positivity)

theorem degree_gate_zero_source_row_sum {Q : Type*} (A : Finset Q) (v k x p y l : Q→ℝ)
    (D M N E J S h K w R : ℝ) (hh : 0<h) (hD : 0≤D)
    (hV : ∀ q∈A,|v q-1|≤D) (hk : ∀ q∈A,0≤k q) (hK : ∑ q∈A,k q≤K)
    (hx : ∀ q∈A,|x q|≤M) (hp : ∀ q∈A,|p q|≤N)
    (he : ∀ q∈A,|y q-p q|≤E)
    (hy : ∀ q∈A,|y q+(S/h)*l q|≤J)
    (hRow : |(∑ q∈A,(S/h)*l q)-2*S*w|≤R) :
    |(∑ q∈A,(v q*(k q-x q-p q)+x q-k q))/h-2*S*w/h|≤
      (D*K+(A.card:ℝ)*(D*(M+N)+E+J)+R)/h := by
  let F := fun q=>v q*(k q-x q-p q)+x q-k q+y q
  let G := fun q=>y q+(S/h)*l q
  have hf : |∑ q∈A,F q|≤D*K+(A.card:ℝ)*(D*(M+N)+E) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (fun q hq=>degree_gate_zero_first_candidate_error (v q) (k q) (x q) (p q) (y q)
      D M N E hD (hk q hq) (hV q hq) (hx q hq) (hp q hq) (he q hq))
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hK hD) _)
  have hg : |∑ q∈A,G q|≤(A.card:ℝ)*J := by
    exact (abs_sum_le_sum_abs _ _).trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hy)
  have hEq : (∑ q∈A,(v q*(k q-x q-p q)+x q-k q))/h-2*S*w/h =
      ((∑ q∈A,F q)-(∑ q∈A,G q)+((∑ q∈A,(S/h)*l q)-2*S*w))/h := by
    simp only [F,G,sum_add_distrib,sum_sub_distrib]
    ring
  rw [hEq,abs_div,abs_of_nonneg hh.le]
  apply div_le_div_of_nonneg_right _ hh.le
  have H := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hf hg)) hRow)
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
