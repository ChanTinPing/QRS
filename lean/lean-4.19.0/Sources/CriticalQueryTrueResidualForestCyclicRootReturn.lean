module

public import CriticalQueryTrueResidualForestCyclicRootSplit
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestOpenTapeWeight (P : V→V→ℝ) : (m : ℕ)→V→V→(Fin m→V)→ℝ
  | 0, x, y, _ => P x y
  | m+1, x, y, g => P x (g 0)*forestOpenTapeWeight P m (g 0) y (fun i=>g i.succ)

theorem forest_open_tape_expectation (P : V→V→ℝ) (x y : V) (m : ℕ) :
    (∑ g : (Fin m→V),forestOpenTapeWeight P m x y g)=
      forestKernelIterate univ P (forestPointAtom y) (m+1) x := by
  induction m generalizing x with
  | zero =>
      change (∑ _g : (Fin 0→V),P x y)=∑ z : V,P x z*forestPointAtom y z
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul,
        forestPointAtom,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  | succ m ih =>
      let e := Fin.consEquiv (fun _ : Fin (m+1)=>V)
      calc
        _ = ∑ t : V×(Fin m→V),P x t.1*forestOpenTapeWeight P m t.1 y t.2 := by
          refine Fintype.sum_equiv e.symm _ _ ?_
          intro g
          rfl
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp_rw [←mul_sum,ih]
          rfl

omit [Fintype V] [DecidableEq V] in
private lemma forest_open_tape_product (P : V→V→ℝ) (x y : V)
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

omit [Fintype V] [DecidableEq V] in
theorem forest_tape_weight_cons (P : V→V→ℝ) (x : V) (m : ℕ) (g : Fin m→V) :
    forestCyclicTapeWeight P ((@Fin.cons m (fun _ : Fin (m+1)=>V)) x g)=forestOpenTapeWeight P m x x g := by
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
  unfold forestCyclicTapeWeight
  rw [Fin.prod_univ_castSucc,hLast,forest_open_tape_product]
  simp_rw [hStep,Fin.cons_zero]


theorem forest_cyclic_root_mass_eq_return
    (P : V→V→ℝ) (x : V) (m : ℕ) :
    forestCyclicRootMass (n:=m+1) P x=
      forestKernelIterate univ P (forestPointAtom x) (m+1) x := by
  classical
  unfold forestCyclicRootMass
  calc
    _ = ∑ t : V×(Fin m→V),if t.1=x then forestCyclicTapeWeight P ((@Fin.cons m (fun _ : Fin (m+1)=>V)) t.1 t.2) else 0 := by
      let e := Fin.consEquiv (fun _ : Fin (m+1)=>V)
      apply Fintype.sum_equiv e.symm
      intro g
      have h := e.apply_symm_apply g
      change (@Fin.cons m (fun _ : Fin (m+1)=>V)) (e.symm g).1 (e.symm g).2=g at h
      rw [h]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type,←forest_open_tape_expectation]
      simp_rw [forest_tape_weight_cons]
      have h (z : V) :
          (∑ g : (Fin m→V),if z=x then forestOpenTapeWeight P m z z g else 0)=
            if z=x then (∑ g : (Fin m→V),forestOpenTapeWeight P m x x g) else 0 := by
        by_cases hz : z=x
        · subst z; simp
        · simp [hz]
      simp_rw [h,sum_ite_eq',mem_univ,ite_true]

end
end JSP960.CriticalQuery.FixedSample

