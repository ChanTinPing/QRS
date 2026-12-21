module

public import CriticalQueryTrueResidualForestCyclicTapeRotation
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

private lemma forest_fin_add_one_val (n : ℕ) [NeZero n] (i : Fin n) :
    ((i+1 : Fin n):ℕ)=((i:ℕ)+1)%n := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

/-- Cutting a closed labeled cyclic tape at a prescribed repeated label
factorizes the weight into two genuine closed tapes sharing only the
root variable. No count of possible repeated labels is used here. -/
theorem forest_cyclic_tape_two_arc_factor
    {a c : ℕ} [NeZero a] [NeZero c] [NeZero (a+c)]
    (P : V→V→ℝ) (g : Fin (a+c)→V)
    (hr : g 0=g (Fin.natAdd a (0 : Fin c))) :
    forestCyclicTapeWeight P g=
      forestCyclicTapeWeight P (fun i : Fin a=>g (Fin.castAdd c i))*
      forestCyclicTapeWeight P (fun i : Fin c=>g (Fin.natAdd a i)) := by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  have h0 : Fin.castAdd c (0 : Fin a)=(0 : Fin (a+c)) := by apply Fin.ext; rfl
  have hfirst (i : Fin a) : g (Fin.castAdd c i + 1)=g (Fin.castAdd c (i+1)) := by
    by_cases h : i.val+1<a
    · congr 1
      apply Fin.ext
      rw [forest_fin_add_one_val]
      change (i.val+1)%(a+c)= ((i+1:Fin a):ℕ)
      rw [forest_fin_add_one_val,Nat.mod_eq_of_lt (by omega : i.val+1<a+c),Nat.mod_eq_of_lt h]
    · have he : i.val+1=a := by have := i.isLt; omega
      have hL : Fin.castAdd c i + 1=Fin.natAdd a (0 : Fin c) := by
        apply Fin.ext
        rw [forest_fin_add_one_val]
        change (i.val+1)%(a+c)=a
        rw [he,Nat.mod_eq_of_lt (by omega : a<a+c)]
      have hR : i+1=(0 : Fin a) := by
        apply Fin.ext
        simp [forest_fin_add_one_val,he]
      rw [hL,hR,h0,hr]
  have hsecond (i : Fin c) : g (Fin.natAdd a i + 1)=g (Fin.natAdd a (i+1)) := by
    by_cases h : i.val+1<c
    · congr 1
      apply Fin.ext
      rw [forest_fin_add_one_val]
      change (a+i.val+1)%(a+c)=a+((i+1:Fin c):ℕ)
      rw [forest_fin_add_one_val,Nat.mod_eq_of_lt (by omega : a+i.val+1<a+c),Nat.mod_eq_of_lt h]
      omega
    · have he : i.val+1=c := by have := i.isLt; omega
      have hL : Fin.natAdd a i + 1=(0 : Fin (a+c)) := by
        apply Fin.ext
        rw [forest_fin_add_one_val]
        change (a+i.val+1)%(a+c)=0
        rw [show a+i.val+1=a+c by omega,Nat.mod_self]
      have hR : i+1=(0 : Fin c) := by
        apply Fin.ext
        simp [forest_fin_add_one_val,he]
      rw [hL,hR,hr]
  unfold forestCyclicTapeWeight
  rw [Fin.prod_univ_add]
  simp_rw [hfirst,hsecond]

end
end JSP960.CriticalQuery.FixedSample

