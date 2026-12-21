module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedWordHost
public import Mathlib.Data.Matrix.Basic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- A word of j free intermediate labels has j+1 link letters.
The start/end are not sampled from the free coordinates. -/
def offLongRootEndpointWordWeight {I : Type*} (P : Matrix I I ℝ) :
    (j : ℕ) → I → I → (Fin j → I) → ℝ
  | 0,x,y,_=>P x y
  | j+1,x,y,w=>P x (w 0)*offLongRootEndpointWordWeight P j (w 0) y (fun k=>w k.succ)

private def offLongRootWordConsEquiv (I : Type*) (j : ℕ) :
    (Fin (j+1)→I) ≃ I×(Fin j→I) where
  toFun w := (w 0,fun k=>w k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by
    funext k
    refine Fin.cases ?_ (fun i=>?_) k <;> simp
  right_inv p := by
    obtain ⟨x,w⟩ := p
    have hw : (fun k : Fin j => Fin.cons (α := fun _ : Fin (j+1) => I) x w k.succ)=w := by
      funext k
      simp
    simp [hw]

theorem off_long_root_endpoint_word_sum {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (j : ℕ) (x y : I) :
    (∑ w : Fin j→I,offLongRootEndpointWordWeight P j x y w)=(P^(j+1)) x y := by
  induction j generalizing x with
  | zero =>
    simp [offLongRootEndpointWordWeight]
  | succ j ih =>
    calc
      _ = ∑ p : I×(Fin j→I),P x p.1*offLongRootEndpointWordWeight P j p.1 y p.2 :=
        Fintype.sum_equiv (offLongRootWordConsEquiv I j) _ _ (fun _=>rfl)
      _ = ∑ z : I, P x z*(∑ w : Fin j→I,offLongRootEndpointWordWeight P j z y w) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro z _
        change (∑ w : Fin j→I, P x z * offLongRootEndpointWordWeight P j z y w) = _
        rw [Finset.mul_sum]
      _ = _ := by
        simp only [ih, pow_succ', Matrix.mul_apply]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
