module

public import CriticalQueryTrueResidualForestCyclicOpenReturn
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_cyclic_weighted_chord_exact
    (P F : V→V→ℝ) (a c : ℕ) :
    (∑ g : (Fin ((a+1)+(c+1))→V),F (g 0) (g (Fin.natAdd (a+1) (0 : Fin (c+1))))*
      forestCyclicTapeWeight P g)=
      ∑ x,∑ y,F x y*forestKernelIterate univ P (forestPointAtom y) (a+1) x*
        forestKernelIterate univ P (forestPointAtom x) (c+1) y := by
  classical
  let e : (Fin ((a+1)+(c+1))→V)≃((Fin (a+1)→V)×(Fin (c+1)→V)) :=
    (Equiv.piCongrLeft' (fun _ : Fin ((a+1)+(c+1))=>V) finSumFinEquiv.symm).trans
    (Equiv.sumArrowEquivProdArrow (Fin (a+1)) (Fin (c+1)) V)
  let L := fun (t : (Fin (a+1)→V)×(Fin (c+1)→V))=>
    F (t.1 0) (t.2 0)*forestArcTapeWeight P t.1 (t.2 0)*forestArcTapeWeight P t.2 (t.1 0)
  let F₀ := fun (x y : V) (g : Fin (a+1)→V)=>if g 0=x then forestArcTapeWeight P g y else 0
  let F₁ := fun (x y : V) (g : Fin (c+1)→V)=>if g 0=y then forestArcTapeWeight P g x else 0
  have h0 : Fin.castAdd (c+1) (0 : Fin (a+1))=(0 : Fin ((a+1)+(c+1))) := by apply Fin.ext; rfl
  have he (g : Fin ((a+1)+(c+1))→V) :
    e g=((fun i=>g (Fin.castAdd (c+1) i)),(fun i=>g (Fin.natAdd (a+1) i))) := rfl
  calc
    _ = ∑ t,L t := by
      refine Fintype.sum_equiv e _ _ ?_
      intro g
      rw [he]
      simp only [L,h0]
      rw [forest_cyclic_tape_open_arc_factor,mul_assoc]
    _ = ∑ x : V,∑ y : V,∑ t : ((Fin (a+1)→V)×(Fin (c+1)→V)),
        F x y*F₀ x y t.1*F₁ x y t.2 := by
      let J := fun (x y : V) (t : ((Fin (a+1)→V)×(Fin (c+1)→V)))=>
        F x y*F₀ x y t.1*F₁ x y t.2
      change (∑ t,L t)=∑ x,∑ y,∑ t,J x y t
      have hj : (∑ x,∑ y,∑ t,J x y t)= ∑ t,∑ x,∑ y,J x y t := by
        calc
          _ = ∑ x,∑ t,∑ y,J x y t := sum_congr rfl (fun x _=>sum_comm)
          _ = _ := sum_comm
      rw [hj]
      apply sum_congr rfl
      intro t _
      unfold J
      let B := fun (x y : V)=>F x y*forestArcTapeWeight P t.1 y*forestArcTapeWeight P t.2 x
      have hPt (x y : V) :
          F x y*F₀ x y t.1*F₁ x y t.2=
            if x=t.1 0 then (if y=t.2 0 then B x y else 0) else 0 := by
        unfold F₀ F₁ B
        by_cases hx : x=t.1 0
        · rw [ite_eq_left hx,ite_eq_left hx.symm]
          by_cases hy : y=t.2 0
          · rw [ite_eq_left hy,ite_eq_left hy.symm]
          · rw [ite_eq_right hy,ite_eq_right (fun h=>hy h.symm),mul_zero]
        · rw [ite_eq_right hx,ite_eq_right (fun h=>hx h.symm),mul_zero,zero_mul]
      have he' (x : V) :
          (∑ y : V,F x y*F₀ x y t.1*F₁ x y t.2)=if x=t.1 0 then B x (t.2 0) else 0 := by
        simp_rw [hPt]
        by_cases hx : x=t.1 0
        · simp only [ite_eq_left hx,sum_ite_eq',mem_univ,ite_true]
        · simp [hx]
      simp_rw [he',sum_ite_eq',mem_univ,ite_true]
      rfl
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [Fintype.sum_prod_type]
      simp_rw [←mul_sum]
      rw [show (∑ g : (Fin (c+1)→V),F₁ x y g)=
        forestKernelIterate univ P (forestPointAtom x) (c+1) y
        from forest_open_arc_weights_eq_kernel P y x c]
      rw [←sum_mul,←mul_sum]
      rw [show (∑ g : (Fin (a+1)→V),F₀ x y g)=
        forestKernelIterate univ P (forestPointAtom y) (a+1) x
        from forest_open_arc_weights_eq_kernel P x y a]

end
end JSP960.CriticalQuery.FixedSample

