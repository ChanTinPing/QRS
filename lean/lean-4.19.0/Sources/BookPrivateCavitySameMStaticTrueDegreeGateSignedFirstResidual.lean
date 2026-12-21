module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRowResidual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNonlinearSource
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedJetForms
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_first_row {T : Type*} (A : Finset T)
    (k v l r u w y : T→ℝ) (a h Z Y B D K : ℝ) (ha : 0≤a) (hh : 0<h)
    (hZ : 0≤Z) (hY : 0≤Y) (hB : 0≤B)
    (hk : ∀ q∈A,0≤k q ∧ a*k q≤1)
    (hv : ∀ q∈A,|v q|≤B ∧ |v q-1|≤D)
    (hK : ∑ q∈A,k q≤K)
    (hl : ∀ q∈A,|l q|≤Z) (hr : ∀ q∈A,|r q|≤Z)
    (hu : ∀ q∈A,|u q|≤Y) (hw : ∀ q∈A,|w q|≤Y) (hy : ∀ q∈A,|y q|≤Y) :
    let raw := ∑ q∈A,(v q*((1-a*k q)*(l q+r q+u q+w q+y q)-k q))
    let linear := ∑ q∈A,(l q+r q)
    |(linear-raw)/h|≤
      ((2*Z)*((A.card:ℝ)*D+a*K)+(3*Y)*B*(A.card:ℝ)+B*K)/h := by
  intro raw linear
  let b := fun q=> (1-a*k q)*v q
  let w₀ := fun q=>1-a*k q
  have hw₀ (q : T) (hq : q∈A) : w₀ q∈Icc (0:ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (hk q hq).2,?_⟩
    exact sub_le_self _ (mul_nonneg ha (hk q hq).1)
  have hD : ∑ q∈A,|b q-1|≤(A.card:ℝ)*D+a*K := by
    apply degree_gate_signed_gate_total_dev A w₀ v D (a*K) hw₀ (fun q hq=>(hv q hq).2)
    change (∑ q∈A,(1-(1-a*k q)))≤_
    simp only [sub_sub_cancel,←mul_sum]
    exact mul_le_mul_of_nonneg_left hK ha
  have hb (q : T) (hq : q∈A) : |b q|≤B := by
    dsimp [b]
    rw [abs_mul,abs_of_nonneg (hw₀ q hq).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw₀ q hq).2).trans (hv q hq).1
  have he : ∑ q∈A,|-(v q*k q)|≤B*K := by
    simp only [abs_neg]
    exact degree_gate_signed_first_source A v k B K hB (fun q hq=>(hv q hq).1)
      (fun q hq=>(hk q hq).1) hK
  have hf := degree_gate_signed_row_residual A b l r u w y (fun q=>-(v q*k q)) h Z Y B _ _ hh hZ hY hB
    hl hr hu hw hy hb hD he
  have hEq : (∑ q∈A,((b q-1)*(l q+r q)+b q*(u q+w q+y q)+ -(v q*k q)))=raw-linear := by
    unfold raw linear
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _=>by dsimp [b]; ring)
  rw [hEq] at hf
  simpa only [abs_div,abs_sub_comm linear raw] using hf

theorem degree_gate_signed_first_incidence
    (k v l r u w : ℝ) (a h Z Y B : ℝ) (ha : 0≤a) (hh : 0<h) (hB : 0≤B)
    (hk : 0≤k) (hk' : a*k≤1) (hv : |v|≤B)
    (hl : |l|≤Z) (hr : |r|≤Z) (hu : |u|≤Y) (hw : |w|≤Y) :
    |v*((1-a*k)*(l+r+u+w)-k)/h|≤ B*(2*Z+2*Y+k)/h := by
  have hW : 0≤1-a*k := sub_nonneg.mpr hk'
  have hX : |l+r+u+w|≤2*Z+2*Y := by
    have H := (abs_add_le (l+r+u) w).trans (add_le_add
      ((abs_add_le (l+r) u).trans (add_le_add ((abs_add_le l r).trans (add_le_add hl hr)) hu)) hw)
    exact H.trans_eq (by ring)
  rw [abs_div,abs_of_nonneg hh.le,abs_mul]
  apply div_le_div_of_nonneg_right _ hh.le
  refine mul_le_mul hv ((abs_sub _ _).trans ?_) (abs_nonneg _) hB
  rw [abs_of_nonneg hk]
  apply add_le_add_right
  rw [abs_mul,abs_of_nonneg hW]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (mul_nonneg ha hk))).trans hX

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
