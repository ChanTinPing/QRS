module

public import CriticalQueryTrueResidualForestCyclicOpenArcs
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

private lemma forest_arc_open_tape_product (P : V→V→ℝ) (x y : V)
    (m : ℕ) (g : Fin m→V) :
    forestOpenTapeWeight P m x y g=
      (∏ i : Fin m,P ((@Fin.cons m (fun _ : Fin (m+1)=>V)) x g i.castSucc) ((@Fin.cons m (fun _ : Fin (m+1)=>V)) x g i.succ))*
        P ((@Fin.cons m (fun _ : Fin (m+1)=>V)) x g (Fin.last m)) y := by
  induction m generalizing x with
  | zero =>
      simp [forestOpenTapeWeight]
  | succ m ih =>
      rw [forestOpenTapeWeight,Fin.prod_univ_succ,ih (g 0) (fun i=>g i.succ)]
      have hf (i : Fin m) : i.succ.castSucc=i.castSucc.succ := by apply Fin.ext; rfl
      have h0 : (Fin.castSucc (0 : Fin (m+1)))=0 := by apply Fin.ext; rfl
      have hl : Fin.last (m+1)=(Fin.last m).succ := by apply Fin.ext; rfl
      simp only [h0,Fin.cons_zero,Fin.cons_succ,hf,hl,mul_assoc]
      congr 2
      apply prod_congr rfl
      intro i _
      congr 1
      · exact (Fin.cases (by rfl) (fun _=>rfl) i.castSucc)
      · congr 1
        exact Fin.cases rfl (fun _=>rfl) (Fin.last m)


theorem forest_arc_tape_weight_cons (P : V→V→ℝ) (x y : V) (m : ℕ)
    (g : Fin m→V) :
    forestArcTapeWeight P ((@Fin.cons m (fun _ : Fin (m+1)=>V)) x g) y=
      forestOpenTapeWeight P m x y g := by
  have hLast : Fin.last m + 1=(0 : Fin (m+1)) := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    change (m+1)%(m+1)=0
    exact Nat.mod_self _
  have hStep (i : Fin m) : i.castSucc+1=i.succ := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
    change (i.val+1)%(m+1)=i.val+1
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  unfold forestArcTapeWeight
  rw [Fin.prod_univ_castSucc,hLast,forest_arc_open_tape_product,ite_eq_left rfl]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [hStep,ite_eq_right (Fin.succ_ne_zero _)]

variable [Fintype V] [DecidableEq V]

theorem forest_open_arc_weights_eq_kernel
    (P : V→V→ℝ) (x y : V) (m : ℕ) :
    (∑ g : (Fin (m+1)→V),if g 0=x then forestArcTapeWeight P g y else 0)=
      forestKernelIterate univ P (forestPointAtom y) (m+1) x := by
  classical
  calc
    _ = ∑ t : V×(Fin m→V),if t.1=x then forestArcTapeWeight P
      ((@Fin.cons m (fun _ : Fin (m+1)=>V)) t.1 t.2) y else 0 := by
      let e := Fin.consEquiv (fun _ : Fin (m+1)=>V)
      apply Fintype.sum_equiv e.symm
      intro g
      have h := e.apply_symm_apply g
      change (@Fin.cons m (fun _ : Fin (m+1)=>V)) (e.symm g).1 (e.symm g).2=g at h
      rw [h]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,←forest_open_tape_expectation]
      simp_rw [forest_arc_tape_weight_cons]
      have h (z : V) :
          (∑ g : (Fin m→V),if z=x then forestOpenTapeWeight P m z y g else 0)=
            if z=x then (∑ g : (Fin m→V),forestOpenTapeWeight P m x y g) else 0 := by
        by_cases hz : z=x
        · subst z; simp
        · simp [hz]
      simp_rw [h,sum_ite_eq',mem_univ,ite_true]

end
end JSP960.CriticalQuery.FixedSample

