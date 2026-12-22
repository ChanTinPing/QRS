module

public import CriticalQueryTrueResidualForestNativePerronCycle
public import CriticalQueryTrueResidualForestCycleTrace
public import CriticalQueryTrueResidualCenter
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem forest_perron_kernel_iterate
    (H : Finset V) (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ) (f : V→ℝ)
    (hLam : lam≠0) (hφ : ∀ x,φ x≠0) (j : ℕ) (x : V) :
    forestKernelIterate H (forestPerronTransition A lam φ) f j x =
      forestKernelIterate H A (fun y=>φ y*f y) j x / (lam^j*φ x) := by
  induction j generalizing x with
  | zero =>
    simp only [forestKernelIterate,pow_zero,one_mul]
    field_simp [hφ]
  | succ j ih =>
    simp only [forestKernelIterate,forestKernelApply,ih]
    rw [sum_div]
    apply sum_congr rfl
    intro y _
    unfold forestPerronTransition
    field_simp [hLam,hφ x,hφ y]
    ring

theorem forest_perron_two_step_codegree
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (φ : V→ℝ)
    (hLam : lam≠0) (hφ : ∀ x,φ x≠0) (x z : V) :
    forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom z) 2 x =
      residualRawTwoWalks G x z * φ z / (lam^2*φ x) := by
  rw [forest_perron_kernel_iterate _ _ _ _ _ hLam hφ]
  have he (y : V) : forestKernelApply univ (forestAdjMatrix G)
      (fun y=>φ y*forestPointAtom z y) y=forestAdjMatrix G y z*φ z := by
    unfold forestKernelApply forestPointAtom
    have h (s : V) : forestAdjMatrix G y s*(φ s*(if s=z then 1 else 0))=
        if s=z then forestAdjMatrix G y z*φ z else 0 := by
      split <;> simp [*]
    simp only [h,sum_ite_eq',mem_univ,ite_true]
  simp only [forestKernelIterate]
  change forestKernelApply univ (forestAdjMatrix G)
    (fun y=>forestKernelApply univ (forestAdjMatrix G) (fun y=>φ y*forestPointAtom z y) y) x /
      (lam^2*φ x)=_
  simp_rw [he]
  congr 1
  unfold forestKernelApply residualRawTwoWalks
  simp only [←mul_assoc,←sum_mul]
  congr 1
  simp only [forestAdjMatrix,neighbors,hostHits,filter_filter,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;> simp [hx,hz,G.adj_comm y z]

theorem forest_perron_weighted_cycle_estimate
    (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ) (b δ : ℝ)
    (hLam : 0<lam) (hφ : ∀ x,0<φ x)
    (hA : ∀ x y,0≤A x y) (hs : ∀ x y,A x y=A y x)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hb : 0≤b) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hB : ∀ x y,forestPerronTransition A lam φ x y≤b)
    (hL2 : ∀ f : V→ℝ,(∑ x,forestPerronMass φ x*
      (forestKernelApply univ (fun a b=>forestPerronTransition A lam φ a b-forestPerronMass φ b) f x)^2)≤
      δ*(∑ x,forestPerronMass φ x*(f x)^2))
    [Nonempty V] (m : ℕ) :
    let n := m+1
    let E := (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))
    |forestInjectiveCycleWeight (n:=n) A/lam^n-1|≤E := by
  dsimp only
  obtain ⟨hP,hRow,_hRev,hStat,hw,hwt⟩ := forest_perron_transition_good A lam φ hA hs hLam hφ hev
  rw [forest_perron_injective_cycle_weight _ lam φ hLam.ne' (fun x=>(hφ x).ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hLam.ne')]
  exact forest_injective_cycle_weight_estimate _ _ b δ hδ hδ1 hb hP hB hRow hStat hw hwt hL2 m

#print axioms forest_perron_weighted_cycle_estimate
end
end JSP960.CriticalQuery.FixedSample

