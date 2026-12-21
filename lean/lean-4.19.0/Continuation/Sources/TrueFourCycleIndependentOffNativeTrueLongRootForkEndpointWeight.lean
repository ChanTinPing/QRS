module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

def offLongRootEndpointLive {I : Type*} (A : I→I→Prop) :
    (j : ℕ) → I → I → (Fin j→I) → Prop
  | 0,x,y,_=>A x y
  | j+1,x,y,w=>A x (w 0) ∧ offLongRootEndpointLive A j (w 0) y (fun i=>w i.succ)

/-- One factor h^{-1} per actual traversed link letter, including
the seam. The outer h converts a link walk to the native seam price. -/
theorem off_long_root_endpoint_weight_eq_indicator
    {I : Type*} (A : I→I→Prop) (P : Matrix I I ℝ) (h : ℝ)
    (hP : ∀ x y,P x y=if A x y then h⁻¹ else 0) (j : ℕ)
    (x y : I) (w : Fin j→I) :
    offLongRootEndpointWordWeight P j x y w=
      if offLongRootEndpointLive A j x y w then (h⁻¹)^(j+1) else 0 := by
  induction j generalizing x with
  | zero => simpa only [offLongRootEndpointWordWeight,offLongRootEndpointLive,zero_add,pow_one] using hP x y
  | succ j ih =>
    simp only [offLongRootEndpointWordWeight,offLongRootEndpointLive,hP,ih]
    by_cases h1 : A x (w 0) <;> by_cases h2 : offLongRootEndpointLive A j (w 0) y (fun i=>w i.succ) <;>
      simp [h1,h2,pow_succ']

theorem off_long_root_endpoint_count_mass
    {I : Type*} [Fintype I] (A : I→I→Prop) (P : Matrix I I ℝ) (h : ℝ) (hh : 0<h)
    (hP : ∀ x y,P x y=if A x y then h⁻¹ else 0)
    (j : ℕ) (s : I) (clean : (Fin j→I)→Prop) :
    h*(∑ w∈(univ.filter clean),offLongRootEndpointWordWeight P j s s w)=
      ((univ.filter (fun w=>clean w∧offLongRootEndpointLive A j s s w)).card:ℝ)/h^j := by
  simp only [off_long_root_endpoint_weight_eq_indicator A P h hP]
  rw [←Finset.sum_filter]
  have hU : ((univ.filter clean).filter (offLongRootEndpointLive A j s s)) =
      univ.filter (fun w=>clean w∧offLongRootEndpointLive A j s s w) := by
    rw [Finset.filter_filter]
  rw [hU,Finset.sum_const,nsmul_eq_mul]
  rw [pow_succ,inv_pow]
  field_simp [hh.ne']
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
