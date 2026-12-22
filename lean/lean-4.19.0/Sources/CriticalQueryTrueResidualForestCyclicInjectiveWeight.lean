module

public import CriticalQueryTrueResidualForestCyclicRootReturn
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_repeat_two_arc_bound (P : V→V→ℝ) (w : V→ℝ)
    (b δ : ℝ) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (a c : ℕ) [NeZero a] [NeZero c] [NeZero (a+c)] :
    forestCyclicTapeCollision P (0 : Fin (a+c)) (Fin.natAdd a (0 : Fin c))≤
      b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^((a+c)/2))) := by
  have ha : 0<a := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : 0<c := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [forest_cyclic_tape_root_split]
  cases a with
  | zero => omega
  | succ a =>
    cases c with
    | zero => omega
    | succ c =>
      simp_rw [forest_cyclic_root_mass_eq_return]
      have hM := forest_two_loop_return_budget (univ:Finset V) P w b δ hδ0 hb
        (fun x _ y _=>hP x y) (fun x _ y _=>hCap x y) (fun x _=>hRow x)
        (fun y _=>hStat y) (fun x _=>hw x) hwt hL2
      by_cases h : a≤c
      · refine (hM a (c+1)).trans ?_
        rw [card_univ]
        apply mul_le_mul_of_nonneg_left _ hb
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.sqrt_le_sqrt
        exact pow_le_pow_of_le_one hδ0 hδ1 (by omega)
      · have e : (∑ x : V,forestKernelIterate univ P (forestPointAtom x) (a+1) x*
            forestKernelIterate univ P (forestPointAtom x) (c+1) x)=
            (∑ x : V,forestKernelIterate univ P (forestPointAtom x) (c+1) x*
            forestKernelIterate univ P (forestPointAtom x) (a+1) x) :=
          sum_congr rfl (fun x _=>mul_comm _ _)
        rw [e]
        refine (hM c (a+1)).trans ?_
        rw [card_univ]
        apply mul_le_mul_of_nonneg_left _ hb
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.sqrt_le_sqrt
        exact pow_le_pow_of_le_one hδ0 hδ1 (by omega)

theorem forest_repeat_collision_bound (P : V→V→ℝ) (w : V→ℝ)
    (b δ : ℝ) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (n : ℕ) [NeZero n] (i j : Fin n) (hij : i≠j) :
    forestCyclicTapeCollision P i j≤b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))) := by
  rw [forest_cyclic_tape_collision_rotation]
  let t := j-i
  change forestCyclicTapeCollision P 0 t≤_
  have ht0 : t≠0 := by
    intro h
    exact hij ((sub_eq_zero.mp h).symm)
  have ht : 0<t.val := Nat.pos_of_ne_zero (fun h=>ht0 (Fin.ext (by simpa using h)))
  have hLt := t.isLt
  generalize ha : t.val=a at ht hLt
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hLt.le
  have hcpos : 0<c := by omega
  have : NeZero a := ⟨ht.ne'⟩
  have : NeZero c := ⟨hcpos.ne'⟩
  subst n
  have he : t=Fin.natAdd a (0 : Fin c) := by apply Fin.ext; simpa using ha
  rw [he]
  exact forest_repeat_two_arc_bound P w b δ hδ0 hδ1 hb hP hCap hRow hStat hw hwt hL2 a c

theorem forest_noninj_closed_walk_budget (P : V→V→ℝ) (w : V→ℝ)
    (b δ : ℝ) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (n : ℕ) [NeZero n] :
    (∑ g : (Fin n→V),if Function.Injective g then 0 else forestCyclicTapeWeight P g)≤
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2)))) :=
  forest_cyclic_tape_collision_noninj_bound P hP _ (by positivity)
    (forest_repeat_collision_bound P w b δ hδ0 hδ1 hb hP hCap hRow hStat hw hwt hL2 n)

theorem forest_all_cyclic_tape_trace (P : V→V→ℝ) (m : ℕ) :
    (∑ g : (Fin (m+1)→V),forestCyclicTapeWeight P g)=forestWalkTrace univ P (m+1) := by
  unfold forestWalkTrace
  simp_rw [←forest_cyclic_root_mass_eq_return]
  unfold forestCyclicRootMass
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp only [sum_ite_eq,mem_univ,ite_true]

theorem forest_injective_cycle_weight_estimate
    (P : V→V→ℝ) (w : V→ℝ)
    (b δ : ℝ) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (m : ℕ) :
    |(∑ g : (Fin (m+1)→V),if Function.Injective g then forestCyclicTapeWeight P g else 0)-1|≤
      (Fintype.card V:ℝ)*Real.sqrt (δ^(m+1))+
      ((m+1:ℕ):ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^((m+1)/2)))) := by
  classical
  let A := ∑ g : (Fin (m+1)→V),if Function.Injective g then forestCyclicTapeWeight P g else 0
  let B := ∑ g : (Fin (m+1)→V),if Function.Injective g then 0 else forestCyclicTapeWeight P g
  have hB0 : 0≤B := sum_nonneg (fun g _=>by
    split
    · exact le_rfl
    · exact prod_nonneg (fun i _=>hP _ _))
  have hB := forest_noninj_closed_walk_budget P w b δ hδ0 hδ1 hb hP hCap hRow hStat hw hwt hL2 (m+1)
  have hT := forest_walk_trace_mixing (univ:Finset V) P w δ hδ0 (fun x _=>hRow x)
    (fun y _=>hStat y) (fun x _=>hw x) hwt hL2 (m+1)
  rw [←forest_all_cyclic_tape_trace,card_univ] at hT
  have hSum : (∑ g : (Fin (m+1)→V),forestCyclicTapeWeight P g)=A+B := by
    unfold A B
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : Function.Injective g <;> simp [hg]
  rw [hSum] at hT
  change |A-1|≤_
  rw [show A-1=(A+B-1)-B by ring,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hB0]
  exact add_le_add hT hB

end
end JSP960.CriticalQuery.FixedSample

