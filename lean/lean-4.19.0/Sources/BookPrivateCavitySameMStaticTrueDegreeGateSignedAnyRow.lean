module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRowResidual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_signed_any_row {T : Type*} (A : Finset T)
    (k v l r u w y err : T→ℝ) (a h Z Y B D K C : ℝ) (ha : 0≤a) (hh : 0<h)
    (hZ : 0≤Z) (hY : 0≤Y) (hB : 0≤B)
    (hk : ∀ q∈A,0≤k q ∧ a*k q≤1)
    (hv : ∀ q∈A,|v q|≤B ∧ |v q-1|≤D)
    (hK : ∑ q∈A,k q≤K)
    (hl : ∀ q∈A,|l q|≤Z) (hr : ∀ q∈A,|r q|≤Z)
    (hu : ∀ q∈A,|u q|≤Y) (hw : ∀ q∈A,|w q|≤Y) (hy : ∀ q∈A,|y q|≤Y)
    (hE : ∑ q∈A,|err q|≤C) :
    let raw := ∑ q∈A,(v q*(1-a*k q)*(l q+r q+u q+w q+y q)+err q)
    let linear := ∑ q∈A,(l q+r q)
    |(linear-raw)/h|≤
      ((2*Z)*((A.card:ℝ)*D+a*K)+(3*Y)*B*(A.card:ℝ)+C)/h := by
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
  have hf := degree_gate_signed_row_residual A b l r u w y err h Z Y B _ _ hh hZ hY hB
    hl hr hu hw hy hb hD hE
  have hEq : (∑ q∈A,((b q-1)*(l q+r q)+b q*(u q+w q+y q)+ err q))=raw-linear := by
    unfold raw linear
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _=>by dsimp [b]; ring)
  rw [hEq] at hf
  simpa only [abs_div,abs_sub_comm linear raw] using hf

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
