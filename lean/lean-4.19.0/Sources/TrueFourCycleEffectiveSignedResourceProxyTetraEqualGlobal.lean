module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerSharp
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

theorem effective_proxy_tetra_global_equal
    {F : Type*} (R : Finset F)
    {D A u : ℝ} (hD : 0<D) (hR : (R.card:ℝ)≤A*D^3) (Ψ C M : F→ℝ)
    (hΨ : ∀ x∈R,|Ψ x|≤(1792/D^2)*Real.exp (-u)*(Real.exp (-u))^2*Real.exp u)
    (hC : ∀ x∈R,|C x|≤(512/D^2)*Real.exp (-u))
    (hM : ∀ x∈R,|M x|≤2*Real.exp (-u)) :
    (∑ x∈R, |Ψ x+M x*C x|)≤2816*A*D*(Real.exp (-u))^2 := by
  have hU' : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hΨ' (x : F) (hx : x∈R) : |Ψ x|≤(1792/D^2)*(Real.exp (-u))^2 :=
    (hΨ x hx).trans_eq (by calc
      _ = (1792/D^2)*(Real.exp (-u))^2*(Real.exp (-u)*Real.exp u) := by ring
      _ = _ := by rw [hU',mul_one])
  have hC' (x : F) (hx : x∈R) : |M x*C x|≤(1024/D^2)*(Real.exp (-u))^2 := by
    rw [abs_mul]
    exact (mul_le_mul (hM x hx) (hC x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑ _x∈R,(2816/D^2)*(Real.exp (-u))^2 := Finset.sum_le_sum (fun x hx=>
      (abs_add_le _ _).trans ((add_le_add (hΨ' x hx) (hC' x hx)).trans_eq (by ring)))
    _ = (R.card:ℝ)*((2816/D^2)*(Real.exp (-u))^2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (A*D^3)*((2816/D^2)*(Real.exp (-u))^2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by field_simp [hD.ne']; ring

#print axioms effective_proxy_tetra_global_equal
end
end JSP960.TrueFourCycle

