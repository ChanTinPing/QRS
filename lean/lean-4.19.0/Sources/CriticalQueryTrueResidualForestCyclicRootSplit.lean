module

public import CriticalQueryTrueResidualForestCyclicArcFactor
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def forestArcEquiv (a c : ℕ) :
    (Fin (a+c)→V)≃((Fin a→V)×(Fin c→V)) :=
  (Equiv.piCongrLeft' (fun _ : Fin (a+c)=>V) finSumFinEquiv.symm).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin c) V)

def forestCyclicRootMass {n : ℕ} [NeZero n] (P : V→V→ℝ) (x : V) : ℝ :=
  ∑ f : (Fin n→V),if f 0=x then forestCyclicTapeWeight P f else 0

theorem forest_cyclic_tape_root_split
    {a c : ℕ} [NeZero a] [NeZero c] [NeZero (a+c)] (P : V→V→ℝ) :
    forestCyclicTapeCollision P 0 (Fin.natAdd a (0 : Fin c))=
      ∑ x : V,forestCyclicRootMass (n:=a) P x * forestCyclicRootMass (n:=c) P x := by
  classical
  let L := fun (f : (Fin a→V)×(Fin c→V))=>
    if f.1 0=f.2 0 then forestCyclicTapeWeight P f.1*forestCyclicTapeWeight P f.2 else 0
  have h0 : Fin.castAdd c (0 : Fin a)=(0 : Fin (a+c)) := by apply Fin.ext; rfl
  have hE (g : Fin (a+c)→V) :
      forestArcEquiv (V:=V) a c g = ((fun i=>g (Fin.castAdd c i)),(fun i=>g (Fin.natAdd a i))) := by
    rfl
  calc
    _ = ∑ f : (Fin a→V)×(Fin c→V),L f := by
      unfold forestCyclicTapeCollision
      refine Fintype.sum_equiv (forestArcEquiv a c) _ _ ?_
      intro g
      rw [hE]
      dsimp [L]
      rw [h0]
      by_cases h : g 0=g (Fin.natAdd a (0 : Fin c))
      · rw [if_pos h,if_pos h]
        exact forest_cyclic_tape_two_arc_factor _ _ h
      · rw [if_neg h,if_neg h]
    _ = ∑ x : V,∑ f : ((Fin a→V)×(Fin c→V)),
          (if f.1 0=x then forestCyclicTapeWeight P f.1 else 0)*
          (if f.2 0=x then forestCyclicTapeWeight P f.2 else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      unfold L
      by_cases he : f.1 0=f.2 0
      · rw [if_pos he]
        have hM (x : V) :
            (if f.1 0=x then forestCyclicTapeWeight P f.1 else 0)*
            (if f.2 0=x then forestCyclicTapeWeight P f.2 else 0) =
              if x=f.1 0 then forestCyclicTapeWeight P f.1*forestCyclicTapeWeight P f.2 else 0 := by
          by_cases h : x=f.1 0
          · rw [if_pos h, if_pos h.symm,if_pos (he.symm.trans h.symm)]
          · rw [if_neg h,if_neg (fun e=>h e.symm),zero_mul]
        simp_rw [hM,sum_ite_eq',mem_univ,if_true]
      · rw [if_neg he]
        apply Eq.symm
        apply sum_eq_zero
        intro x _
        by_cases hx : f.1 0=x
        · have hno : ¬f.2 0=x := fun hy=>he (hx.trans hy.symm)
          rw [if_neg hno,mul_zero]
        · rw [if_neg hx,zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type]
      unfold forestCyclicRootMass
      rw [sum_mul]
      simp only [mul_sum]

end
end JSP960.CriticalQuery.FixedSample

