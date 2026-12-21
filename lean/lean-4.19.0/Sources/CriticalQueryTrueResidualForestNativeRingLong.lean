module

public import CriticalQueryTrueResidualForestNativeRingTrace
public import CriticalQueryTrueResidualForestNativeWeightedCycle
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_repeat_long_arc_budget (P : V→V→ℝ) (b E : ℝ) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hTrace : ∀ j,6≤j→forestWalkTrace univ P j≤1+E)
    (n : ℕ) [NeZero n] (hn : 12≤n) (i j : Fin n) (hij : i≠j) :
    forestCyclicTapeCollision P i j≤b*(1+E) := by
  have ht (a c : ℕ) (ha : 0<a) (hc : 6≤c) :
      (∑ x,forestKernelIterate univ P (forestPointAtom x) a x*
        forestKernelIterate univ P (forestPointAtom x) c x)≤b*(1+E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hTrace c hc) hb)
    unfold forestWalkTrace
    rw [mul_sum]
    cases a with
    | zero => omega
    | succ a =>
      exact sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_right
        (forest_kernel_atom_return_cap univ P (fun x _ y _=>hP x y) (fun x _=>hRow x)
          b (fun x _ y _=>hCap x y) x hx a x hx)
        (forest_kernel_atom_iterate_nonneg univ P (fun x _ y _=>hP x y) x c x hx))
  rw [forest_cyclic_tape_collision_rotation]
  let t := j-i
  change forestCyclicTapeCollision P 0 t≤_
  have ht0 : t≠0 := by
    intro h
    exact hij ((sub_eq_zero.mp h).symm)
  have hp : 0<t.val := Nat.pos_of_ne_zero (fun h=>ht0 (Fin.ext (by simpa using h)))
  have hLt := t.isLt
  generalize ha : t.val=a at hp hLt
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hLt.le
  have hcpos : 0<c := by omega
  haveI : NeZero a := ⟨hp.ne'⟩
  haveI : NeZero c := ⟨hcpos.ne'⟩
  subst n
  have he : t=Fin.natAdd a (0 : Fin c) := by apply Fin.ext; simpa using ha
  rw [he,forest_cyclic_tape_root_split]
  cases a with
  | zero => omega
  | succ a =>
    cases c with
    | zero => omega
    | succ c =>
      simp_rw [forest_cyclic_root_mass_eq_return]
      by_cases h : 6≤c+1
      · exact ht (a+1) (c+1) (by omega) h
      · simp_rw [mul_comm (forestKernelIterate univ P (forestPointAtom _) (a+1) _)]
        exact ht (c+1) (a+1) (by omega) (by omega)

theorem forest_reversible_large_cycle_relative (P : V→V→ℝ) (w : V→ℝ)
    (b δ E : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b) (hE : 0≤E)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1) (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hDB : ∀ x y,w x*P x y=w y*P y x)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (hSix : forestWalkTrace univ P 6-1≤E) (m : ℕ) (hm : 12≤m+1) :
    |forestInjectiveCycleWeight (n:=m+1) P-1|≤Real.sqrt (δ^(m+1-6))*E+(m+1:ℕ)^2*(b*(1+E)) := by
  have hTr (j : ℕ) (hj : 6≤j) : |forestWalkTrace univ P j-1|≤Real.sqrt (δ^(j-6))*E := by
    have h := forest_reversible_trace_six_budget univ P w δ hδ (fun x _=>hRow x)
      (fun y _=>hStat y) (fun x _=>hw x) hwt
      (fun x _ y _=>hDB x y) hL2 (j-6)
    rw [Nat.sub_add_cancel hj] at h
    unfold forestWalkTrace
    rw [←hwt,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (h.trans ?_)
    exact mul_le_mul_of_nonneg_left hSix (Real.sqrt_nonneg _)
  have hU (j : ℕ) (hj : 6≤j) : forestWalkTrace univ P j≤1+E := by
    have hp : Real.sqrt (δ^(j-6))≤1 := by
      rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt (pow_le_one₀ hδ hδ1)
    have h := (hTr j hj).trans (by simpa using mul_le_mul_of_nonneg_right hp hE)
    linarith only [(abs_le.mp h).2]
  let F := ∑ g : (Fin (m+1)→V),if Function.Injective g then 0 else forestCyclicTapeWeight P g
  have hF : 0≤F := sum_nonneg (fun g _=>by split <;> first | exact le_rfl | exact prod_nonneg (fun _ _=>hP _ _))
  have hB := forest_cyclic_tape_collision_noninj_bound P hP (b*(1+E)) (by positivity)
    (forest_repeat_long_arc_budget P b E hb hP hCap hRow hU (m+1) hm)
  have hA := hTr (m+1) (by omega)
  rw [←forest_all_cyclic_tape_trace] at hA
  have hSum : (∑ g : (Fin (m+1)→V),forestCyclicTapeWeight P g)=
      forestInjectiveCycleWeight (n:=m+1) P+F := by
    unfold forestInjectiveCycleWeight F
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : Function.Injective g <;> simp [hg]
  rw [hSum] at hA
  rw [show forestInjectiveCycleWeight (n:=m+1) P-1=
    (forestInjectiveCycleWeight (n:=m+1) P+F-1)+(-F) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg,abs_of_nonneg hF]; exact add_le_add hA hB)

#print axioms forest_reversible_large_cycle_relative
end
end JSP960.CriticalQuery.FixedSample
