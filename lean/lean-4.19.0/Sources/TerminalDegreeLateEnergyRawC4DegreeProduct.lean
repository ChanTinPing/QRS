module

public import TerminalDegreeLateEnergyRawC4CenteredIdentity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

theorem raw_degree_product_exact {V : Type*} [Fintype V]
    (A : V→V→ℝ) (hSym : ∀ x y,A x y=A y x)
    (d : V→ℝ) (hRow : ∀ x,∑ y,A x y=d x)
    (D : ℝ) (hCenter : (∑ x,(d x-D))=0) :
    let f := fun x=>d x-D
    let U := ∑ x,(f x)^2
    let R := ∑ x,∑ y,A x y*f x*f y
    (∑ x,∑ y,A x y*(d x-1)*(d y-1))=
      (Fintype.card V:ℝ)*D*(D-1)^2+2*(D-1)*U+R := by
  intro f U R
  have hF : ∑ x,f x=0 := hCenter
  have hD : ∑ x,d x=(Fintype.card V:ℝ)*D := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at hCenter
    linarith only [hCenter]
  have hFD : ∑ x,f x*d x=U := by
    calc
      _ = ∑ x,((f x)^2+D*f x) := by
        apply sum_congr rfl; intro x _
        dsimp [f]
        ring
      _ = _ := by rw [sum_add_distrib,←mul_sum,hF,mul_zero,add_zero]
  have hLeft : (∑ x,∑ y,A x y*f x)=U := by
    simp_rw [←sum_mul,hRow,mul_comm (a:=d _)]
    exact hFD
  have hRight : (∑ x,∑ y,A x y*f y)=U := by
    rw [sum_comm]
    simp_rw [hSym,←sum_mul,hRow,mul_comm (a:=d _)]
    exact hFD
  have hProd (x y : V) :
      A x y*(d x-1)*(d y-1) =
        (D-1)^2*A x y+(D-1)*(A x y*f x)+(D-1)*(A x y*f y)+A x y*f x*f y := by
    dsimp [f]
    ring
  simp_rw [hProd,sum_add_distrib,←mul_sum,hLeft,hRight,hRow,hD]
  change (D-1)^2*((Fintype.card V:ℝ)*D)+(D-1)*U+(D-1)*U+R = _
  ring

#print axioms raw_degree_product_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
