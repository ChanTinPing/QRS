module

public import Response.SATModel.Clock
@[expose] public section

/-!
A finite family is filtered by independent, uniform tests. A test is its **set
of survivors**. There is no probability space of infinite trajectories: each
quantity below is a finite expectation on a specified number of steps.
-/

noncomputable section
namespace Response.SATModel.Walk
open Finset
open scoped BigOperators

variable {A I J : Type} [Fintype I] [Fintype J]

def run (X : I → Set A) : ℕ → (Set A → ℝ) → Set A → ℝ
  | 0, f, U => f U
  | n+1, f, U => 𝔼 i, run X n f (U ∩ X i)

theorem run_mono (X : I → Set A) (k : ℕ) {f g : Set A → ℝ} {U : Set A}
    (h : ∀ V ⊆ U, f V ≤ g V) : run X k f U ≤ run X k g U := by
  induction k generalizing U with
  | zero => exact h _ Set.Subset.rfl
  | succ k ih =>
    simp only [run]
    exact expect_le_expect fun _ _ => ih fun _ hv => h _ (hv.trans Set.inter_subset_left)

theorem run_nonneg (X : I → Set A) (k : ℕ) {f : Set A → ℝ} (U : Set A)
    (h : ∀ V, 0 ≤ f V) : 0 ≤ run X k f U := by
  induction k generalizing U with
  | zero => exact h _
  | succ k ih => exact expect_nonneg fun _ _ => ih _

theorem run_add (X : I → Set A) (k : ℕ) (f g : Set A → ℝ) (U : Set A) :
    run X k (fun V => f V + g V) U = run X k f U + run X k g U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, expect_add_distrib]

theorem run_sub (X : I → Set A) (k : ℕ) (f g : Set A → ℝ) (U : Set A) :
    run X k (fun V => f V - g V) U = run X k f U - run X k g U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, expect_sub_distrib]

theorem run_mul (X : I → Set A) (k : ℕ) (a : ℝ) (f : Set A → ℝ) (U : Set A) :
    run X k (fun V => a * f V) U = a * run X k f U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, ← mul_expect]

theorem run_sum (X : I → Set A) (k : ℕ) {ι : Type} (s : Finset ι)
    (f : ι → Set A → ℝ) (U : Set A) :
    run X k (fun V => ∑ i ∈ s, f i V) U = ∑ i ∈ s, run X k (f i) U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, expect_sum_comm]

theorem run_expect (X : I → Set A) (k : ℕ) (f : J → Set A → ℝ) (U : Set A) :
    run X k (fun V => 𝔼 i, f i V) U = 𝔼 i, run X k (f i) U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih]
    exact expect_comm _ _ _

theorem run_append (X : I → Set A) (k m : ℕ) (f : Set A → ℝ) (U : Set A) :
    run X k (run X m f) U = run X (k+m) f U := by
  induction k generalizing U with
  | zero => simp [run]
  | succ k ih => simp only [run, ih, Nat.succ_add]

theorem run_restrict (X : I → Set A) (k : ℕ) (f : Set A → ℝ) (U W : Set A) :
    run X k (fun V => f (V ∩ W)) U = run X k f (U ∩ W) := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, Set.inter_right_comm _ _ W]

theorem run_commute (X : I → Set A) (Y : J → Set A) (k m : ℕ) (f : Set A → ℝ) (U : Set A) :
    run X k (run Y m f) U = run Y m (run X k f) U := by
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    simp only [run, run_expect, run_restrict, ih]

theorem run_antitone (X : I → Set A) (k : ℕ) {f : Set A → ℝ}
    (hf : Antitone f) : Antitone (run X k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro U V h
    simp only [run]
    exact expect_le_expect fun _ _ => ih (Set.inter_subset_inter_left _ h)

open scoped Classical in
def dead (U : Set A) : ℝ := if U = ∅ then 1 else 0

def live (U : Set A) : ℝ := 1 - dead U

theorem dead_empty : dead (∅ : Set A) = 1 := ite_eq_left rfl
theorem dead_eq {U : Set A} (h : U.Nonempty) : dead U = 0 := ite_eq_right h.ne_empty
theorem live_empty : live (∅ : Set A) = 0 := by simp [live, dead_empty]
theorem live_eq {U : Set A} (h : U.Nonempty) : live U = 1 := by simp [live, dead_eq h]
theorem dead_mem (U : Set A) : dead U ∈ Set.Icc (0 : ℝ) 1 := by
  unfold dead
  split <;> simp
theorem live_mem (U : Set A) : live U ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (dead_mem U).2,sub_le_self _ (dead_mem U).1⟩

theorem dead_antitone : Antitone (@dead A) := by
  intro U V h
  rcases Set.eq_empty_or_nonempty V with rfl|hv
  · rw [Set.eq_empty_of_subset_empty h]
  · rw [dead_eq hv]
    exact (dead_mem _).1

theorem live_mono : Monotone (@live A) :=
  fun _ _ h => sub_le_sub_left (dead_antitone h) _

variable [Nonempty I]

theorem run_const (X : I → Set A) (k : ℕ) (c : ℝ) (U : Set A) :
    run X k (fun _ => c) U = c := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih => simp only [run, ih, Fintype.expect_const]

theorem run_empty (X : I → Set A) (k : ℕ) (f : Set A → ℝ) :
    run X k f ∅ = f ∅ := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, Set.empty_inter, ih, Fintype.expect_const]

theorem run_unit (X : I → Set A) (k : ℕ) {f : Set A → ℝ}
    (hf : ∀ U, f U ∈ Set.Icc (0:ℝ) 1) (U : Set A) :
    run X k f U ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨run_nonneg X _ _ fun V => (hf V).1, ?_⟩
  exact (run_mono X k (f := f) (g := fun _ => 1) (U := U)
    (fun V _ => (hf V).2)).trans_eq (run_const _ _ _ _)

theorem dead_step (X : I → Set A) (k : ℕ) (U : Set A) :
    run X k dead U ≤ run X (k+1) dead U := by
  rw [run]
  exact le_expect univ_nonempty fun _ _ =>
    run_antitone X k dead_antitone Set.inter_subset_left

theorem run_live (X : I → Set A) (k : ℕ) (U : Set A) :
    run X k live U = 1 - run X k dead U := by
  unfold live
  rw [run_sub,run_const]

theorem live_antitone (X : I → Set A) (U : Set A) : Antitone (fun k => run X k live U) := by
  apply antitone_nat_of_succ_le
  intro k
  simp only [run_live]
  exact sub_le_sub_left (dead_step _ _ _) _

omit [Nonempty I] in
/-- Sum the cost of one insertion over *all* query times. -/
theorem hazard_telescope (X : I → Set A) (k : ℕ) (U : Set A) :
    (∑ i ∈ range k, run X i (fun V => run X 1 dead V - dead V) U) =
      run X k dead U - dead U := by
  simp only [run_sub, run_append]
  exact sum_range_sub (fun i => run X i dead U) k

def surviving {m : ℕ} (U : Set A) (X : I → Set A) (F : Fin m → I) : Set A :=
  {x | x ∈ U ∧ ∀ i, x ∈ X (F i)}

omit [Fintype I] [Nonempty I] in
theorem surviving_cons {m : ℕ} (X : I → Set A) (U : Set A) (i : I) (F : Fin m → I) :
    surviving U X (Fin.cons (α := fun _ => I) i F) = surviving (U ∩ X i) X F := by
  ext x
  simp only [surviving,Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ,and_assoc]

theorem run_formula (X : I → Set A) (m : ℕ) (f : Set A → ℝ) (U : Set A) :
    run X m f U = 𝔼 F : Fin m → I, f (surviving U X F) := by
  induction m generalizing U with
  | zero =>
    have h (F : Fin 0 → I) : surviving U X F = U := by ext; simp [surviving]
    simp only [run,h,Fintype.expect_const]
  | succ m ih => simp only [run,expect_cons,surviving_cons,ih]

end Response.SATModel.Walk

#print axioms Response.SATModel.Walk.hazard_telescope
#print axioms Response.SATModel.Walk.run_formula
