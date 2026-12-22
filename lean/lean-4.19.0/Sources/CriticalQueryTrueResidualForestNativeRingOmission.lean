module

public import CriticalQueryTrueResidualForestCyclicInjectiveWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_cyclic_omitted_position_rotate (A : V→V→ℝ) (J : Finset V)
    (m : ℕ) [NeZero m] (i : Fin m) :
    (∑ g : (Fin m→V),if g i∈J then forestCyclicTapeWeight A g else 0)=
      ∑ x∈J,forestCyclicRootMass (n:=m) A x := by
  calc
    _ = ∑ g : (Fin m→V),if g 0∈J then forestCyclicTapeWeight A g else 0 := by
      refine Fintype.sum_equiv
        (Equiv.piCongrLeft (fun _ : Fin m=>V) (Equiv.addRight (-i))) _ _ ?_
      intro g
      have he : (Equiv.piCongrLeft (fun _ : Fin m=>V) (Equiv.addRight (-i))) g = fun c=>g (c+i) := by
        funext c
        simp [Equiv.piCongrLeft,Equiv.addRight]
      simp only [he,zero_add,forest_cyclic_tape_rotation]
    _ = _ := by
      unfold forestCyclicRootMass
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      by_cases h : g 0∈J
      · rw [ite_eq_left h]
        simp_rw [eq_comm (a:=g 0)]
        rw [sum_ite_eq',ite_eq_left h]
      · rw [ite_eq_right h]
        simp_rw [eq_comm (a:=g 0)]
        rw [sum_ite_eq',ite_eq_right h]

theorem forest_cyclic_omission_budget (A : V→V→ℝ) (J : Finset V)
    (hA : ∀ x y,0≤A x y) (m : ℕ) [NeZero m]
    (C : ℝ) (hC : ∀ x∈J,forestCyclicRootMass (n:=m) A x≤C) :
    (∑ g : (Fin m→V),if Function.Injective g ∧ ∃ i,g i∈J
      then forestCyclicTapeWeight A g else 0)≤(m:ℝ)*(J.card:ℝ)*C := by
  calc
    _ ≤ ∑ g : (Fin m→V),∑ i : Fin m,if g i∈J then forestCyclicTapeWeight A g else 0 := by
      apply sum_le_sum
      intro g _
      have hn : 0≤forestCyclicTapeWeight A g := prod_nonneg (fun _ _=>hA _ _)
      split
      · rename_i hg
        obtain ⟨i,hi⟩ := hg.2
        simpa only [ite_eq_left hi] using single_le_sum (f:=fun i : Fin m=>
          if g i∈J then forestCyclicTapeWeight A g else 0)
          (fun j _=>by split <;> positivity) (mem_univ i)
      · exact sum_nonneg (fun j _=>by split <;> positivity)
    _ ≤ _ := by
      rw [sum_comm]
      simp_rw [forest_cyclic_omitted_position_rotate A J m]
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=J) hC

theorem forest_kernel_return_from_three_uniform (A : V→V→ℝ)
    (D C : ℝ) (hD : 0≤D) (hC : 0≤C) (hA : ∀ x y,0≤A x y)
    (hDmax : ∀ x,forestHostDegree univ A x≤D)
    (hThree : ∀ x y,forestKernelIterate univ A (forestPointAtom y) 3 x≤C)
    (m : ℕ) (x y : V) :
    forestKernelIterate univ A (forestPointAtom y) (m+3) x≤C*D^m := by
  induction m generalizing x with
  | zero => simpa using hThree x y
  | succ m ih =>
    change (∑ u,A x u*forestKernelIterate univ A (forestPointAtom y) (m+3) u)≤_
    calc
      _ ≤ ∑ u,A x u*(C*D^m) :=
        sum_le_sum (fun u _=>mul_le_mul_of_nonneg_left (ih u) (hA x u))
      _ = forestHostDegree univ A x*(C*D^m) := by rw [←sum_mul]; rfl
      _ ≤ D*(C*D^m) := mul_le_mul_of_nonneg_right (hDmax x) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem forest_cyclic_long_omission_from_three (A : V→V→ℝ) (J : Finset V)
    (D C : ℝ) (hD : 0≤D) (hC : 0≤C) (hA : ∀ x y,0≤A x y)
    (hDmax : ∀ x,forestHostDegree univ A x≤D)
    (hThree : ∀ x y,forestKernelIterate univ A (forestPointAtom y) 3 x≤C)
    (m : ℕ) :
    (∑ g : (Fin (m+3)→V),if Function.Injective g ∧ ∃ i,g i∈J
      then forestCyclicTapeWeight A g else 0)≤((m+3:ℕ):ℝ)*(J.card:ℝ)*(C*D^m) := by
  apply forest_cyclic_omission_budget A J hA (m+3)
  intro x _
  change forestCyclicRootMass (n:=(m+2)+1) A x ≤ _
  rw [forest_cyclic_root_mass_eq_return]
  exact forest_kernel_return_from_three_uniform A D C hD hC hA hDmax hThree m x x

#print axioms forest_cyclic_long_omission_from_three
#print axioms forest_cyclic_omission_budget
end
end JSP960.CriticalQuery.FixedSample
