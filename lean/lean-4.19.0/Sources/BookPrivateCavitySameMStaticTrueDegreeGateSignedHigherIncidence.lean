module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedHigherForcing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_incidence_with_source
    (v k l r u w err : ℝ) (a h M N B D : ℝ)
    (ha : 0≤a) (hh : 0<h) (hB : 0≤B) (hk : 0≤k) (hk' : a*k≤1)
    (hv : |v|≤B) (hl : |l|≤M) (hr : |r|≤M) (hu : |u|≤N) (hw : |w|≤N)
    (hD : |err|≤D) :
    |(v*(1-a*k)*(l+r+u+w)+err)/h| ≤ (B*(2*M+2*N)+D)/h := by
  have hW : 0≤1-a*k := sub_nonneg.mpr hk'
  have hX : |l+r+u+w|≤2*M+2*N := by
    have H := (abs_add_le (l+r+u) w).trans (add_le_add
      ((abs_add_le (l+r) u).trans (add_le_add ((abs_add_le l r).trans (add_le_add hl hr)) hu)) hw)
    exact H.trans_eq (by ring)
  rw [abs_div,abs_of_nonneg hh.le]
  apply div_le_div_of_nonneg_right _ hh.le
  refine (abs_add_le _ _).trans (add_le_add ?_ hD)
  rw [abs_mul,abs_mul,abs_of_nonneg hW]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (mul_nonneg ha hk))).trans hv)
    hX (abs_nonneg _) hB

theorem degree_gate_signed_second_incidence_source
    (v k x c : ℝ) (a B P D : ℝ) (ha : 0≤a) (hB : 0≤B) (hP : 0≤P)
    (hk : 0≤k) (hk' : a*k≤1) (hv : |v|≤B) (hx : |x|≤P) (hc : |c|≤D) :
    |v*((1-a*k)*(c+x^2)-2*k*x)|≤B*(D+P^2+2*P*k) := by
  simpa using degree_gate_signed_second_nonlinear_with_denom (Finset.univ : Finset Unit)
    (fun _=>v) (fun _=>k) (fun _=>x) (fun _=>c) a B P k D hB hP ha
    (fun _ _=>hv) (fun _ _=>⟨hk,hk'⟩) (fun _ _=>hx) (fun _ _=>hc) (by simp)

theorem degree_gate_signed_third_incidence_source
    (v k x y c : ℝ) (a B P Q D : ℝ) (ha : 0≤a) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q)
    (hk : 0≤k) (hk' : a*k≤1) (hv : |v|≤B) (hx : |x|≤P) (hy : |y|≤Q) (hc : |c|≤D) :
    |v*((1-a*k)*(c+3*x*y+x^3)-3*k*(y+x^2))|≤B*(D+3*P*Q+P^3+3*(Q+P^2)*k) := by
  simpa using degree_gate_signed_third_nonlinear_with_denom (Finset.univ : Finset Unit)
    (fun _=>v) (fun _=>k) (fun _=>x) (fun _=>y) (fun _=>c) a B P Q k D hB hP hQ ha
    (fun _ _=>hv) (fun _ _=>⟨hk,hk'⟩) (fun _ _=>hx) (fun _ _=>hy) (fun _ _=>hc) (by simp)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
