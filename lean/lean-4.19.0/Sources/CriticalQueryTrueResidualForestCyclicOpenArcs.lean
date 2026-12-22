module

public import CriticalQueryTrueResidualForestCyclicRootReturn
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

private lemma forest_fin_add_one_val (n : ℕ) [NeZero n] (i : Fin n) :
    ((i+1 : Fin n):ℕ)=((i:ℕ)+1)%n := by
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]


def forestArcTapeWeight {n : ℕ} [NeZero n] (P : V→V→ℝ) (g : Fin n→V) (z : V) : ℝ :=
  ∏ i : Fin n,P (g i) (if i+1=0 then z else g (i+1))

/-- Reading a chord splits a labeled cycle into its two open arcs. Each arc
terminates at the first label of the other; there is no condition that
the two endpoints coincide. -/
theorem forest_cyclic_tape_open_arc_factor
    {a c : ℕ} [NeZero a] [NeZero c] [NeZero (a+c)]
    (P : V→V→ℝ) (g : Fin (a+c)→V) :
    forestCyclicTapeWeight P g=
      forestArcTapeWeight P (fun i : Fin a=>g (Fin.castAdd c i)) (g (Fin.natAdd a (0 : Fin c)))*
      forestArcTapeWeight P (fun i : Fin c=>g (Fin.natAdd a i)) (g 0) := by
  have ha := Nat.pos_of_ne_zero (NeZero.ne a)
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  have hfirst (i : Fin a) : g (Fin.castAdd c i + 1)=
      if i+1=0 then g (Fin.natAdd a (0 : Fin c)) else g (Fin.castAdd c (i+1)) := by
    by_cases h : i.val+1<a
    · have hne : i+1≠(0 : Fin a) := by
        intro h0
        have he := congrArg Fin.val h0
        rw [forest_fin_add_one_val,Nat.mod_eq_of_lt h] at he
        change i.val+1=0 at he
        omega
      rw [ite_eq_right hne]
      congr 1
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
      rw [hL,ite_eq_left hR]
  have hsecond (i : Fin c) : g (Fin.natAdd a i + 1)=
      if i+1=0 then g 0 else g (Fin.natAdd a (i+1)) := by
    by_cases h : i.val+1<c
    · have hne : i+1≠(0 : Fin c) := by
        intro h0
        have he := congrArg Fin.val h0
        rw [forest_fin_add_one_val,Nat.mod_eq_of_lt h] at he
        change i.val+1=0 at he
        omega
      rw [ite_eq_right hne]
      congr 1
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
      rw [hL,ite_eq_left hR]
  unfold forestCyclicTapeWeight forestArcTapeWeight
  rw [Fin.prod_univ_add]
  simp_rw [hfirst,hsecond]

end
end JSP960.CriticalQuery.FixedSample

