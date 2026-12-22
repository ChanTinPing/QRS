module

public import CriticalQueryTrueResidualForestNativeEarPolygon
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical Fin.NatCast
noncomputable section

theorem forest_fin_cycle_forward_iterate (n : ℕ) [NeZero n] (x : Fin n) (j : ℕ) :
    ((Equiv.addRight (1:Fin n))^[j]) x=x+(j:Fin n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    change x+(j:Fin n)+1=x+((j+1:ℕ):Fin n)
    rw [Nat.cast_succ,add_assoc]

theorem forest_fin_cycle_backward_iterate (n : ℕ) [NeZero n] (x : Fin n) (j : ℕ) :
    ((Equiv.addRight (1:Fin n)).symm^[j]) x=x-(j:Fin n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Equiv.addRight_symm_apply,Nat.cast_succ]
    abel

theorem forest_fin_cycle_forward_orbit_injective (n : ℕ) [NeZero n] (x : Fin n)
    (i j : ℕ) (hi : i<n) (hj : j<n)
    (h : ((Equiv.addRight (1:Fin n))^[i]) x=((Equiv.addRight (1:Fin n))^[j]) x) : i=j := by
  rw [forest_fin_cycle_forward_iterate,forest_fin_cycle_forward_iterate] at h
  have H := congrArg Fin.val (add_left_cancel h)
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using! H

theorem forest_fin_cycle_backward_orbit_injective (n : ℕ) [NeZero n] (x : Fin n)
    (i j : ℕ) (hi : i<n) (hj : j<n)
    (h : ((Equiv.addRight (1:Fin n)).symm^[i]) x=((Equiv.addRight (1:Fin n)).symm^[j]) x) : i=j := by
  rw [forest_fin_cycle_backward_iterate,forest_fin_cycle_backward_iterate] at h
  have H := congrArg Fin.val (sub_right_inj.mp h)
  simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using! H

theorem forest_fin_cycle_nonempty_closed (n : ℕ) [NeZero n] (S : Finset (Fin n))
    (hS : S.Nonempty) (hNext : ∀ x∈S,x+1∈S) : S=univ := by
  obtain ⟨x,hx⟩ := hS
  have h (j : ℕ) : x+(j:Fin n)∈S := by
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [Nat.cast_succ,←add_assoc]; exact hNext _ ih
  ext y
  have hh := h (y-x).val
  rw [Fin.cast_val_eq_self,add_comm,sub_add_cancel] at hh
  simp [hh]

#print axioms forest_fin_cycle_nonempty_closed

structure ForestCyclicEarCode (V : Type*) (n : ℕ) where
  departure : Fin n
  outside : List V
  reentry : Fin n
  forward : Bool

def forestPolygonDirection (n : ℕ) [NeZero n] (d : Bool) : Equiv.Perm (Fin n) :=
  if d then Equiv.addRight 1 else (Equiv.addRight 1).symm

def ForestCyclicEarCode.arcSpec {V : Type*} {n : ℕ} [NeZero n]
    (e e' : ForestCyclicEarCode V n) (l : List (Fin n)) : Prop :=
  l.length<n ∧
  List.IsChain (fun x y=>y=forestPolygonDirection n e.forward x) (e.reentry::l) ∧
  (e.reentry::l).getLastD e.reentry=e'.departure

theorem forest_ear_arc_completion_unique {V : Type*} {n : ℕ} [NeZero n]
    (e e' : ForestCyclicEarCode V n) {l r : List (Fin n)}
    (hl : e.arcSpec e' l) (hr : e.arcSpec e' r) : l=r := by
  obtain ⟨hLen,hL,hEnd⟩ := hl
  obtain ⟨hLen',hR,hEnd'⟩ := hr
  refine forest_polygon_directed_endpoints_unique _ _ _ _ hL hR (hEnd.trans hEnd'.symm) ?_
  have hTop : max l.length r.length<n := max_lt hLen hLen'
  intro i j hi hj h
  have hI := hi.trans_lt hTop
  have hJ := hj.trans_lt hTop
  cases hD : e.forward
  · exact forest_fin_cycle_backward_orbit_injective n e.reentry i j hI hJ
      (by simpa only [forestPolygonDirection,hD,Bool.false_eq_true,ite_false] using h)
  · exact forest_fin_cycle_forward_orbit_injective n e.reentry i j hI hJ
      (by simpa only [forestPolygonDirection,hD,ite_true] using h)

theorem forest_ear_full_arc_completion_unique {V : Type*} {n k : ℕ} [NeZero n] [NeZero k]
    (code : Fin k→ForestCyclicEarCode V n) (l r : Fin k→List (Fin n))
    (hl : ∀ i,(code i).arcSpec (code (i+1)) (l i))
    (hr : ∀ i,(code i).arcSpec (code (i+1)) (r i)) : l=r := by
  funext i
  exact forest_ear_arc_completion_unique _ _ (hl i) (hr i)

#print axioms forest_ear_full_arc_completion_unique
end
end JSP960.CriticalQuery.FixedSample
