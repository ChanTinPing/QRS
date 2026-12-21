module

public import CriticalQueryTrueResidualForestPhysicalCycleCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestPerronTransition (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ) (x y : V) :=
  A x y*φ y/(lam*φ x)

def forestPerronMass (φ : V→ℝ) (x : V) :=
  φ x^2/(∑ y,φ y^2)

omit [DecidableEq V] in
theorem forest_perron_transition_good (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ)
    (hA : ∀ x y,0≤A x y) (hSym : ∀ x y,A x y=A y x)
    (hLam : 0<lam) (hφ : ∀ x,0<φ x)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x) [Nonempty V] :
    let P := forestPerronTransition A lam φ
    let w := forestPerronMass φ
    (∀ x y,0≤P x y) ∧ (∀ x,∑ y,P x y=1) ∧
    (∀ x y,w x*P x y=w y*P y x) ∧ (∀ y,∑ x,w x*P x y=w y) ∧
    (∀ x,0<w x) ∧ (∑ x,w x)=1 := by
  dsimp only
  let P := forestPerronTransition A lam φ
  let w := forestPerronMass φ
  let S : ℝ := ∑ y,φ y^2
  have hS : 0<S := by
    obtain ⟨x⟩ := ‹Nonempty V›
    exact sum_pos' (fun y _=>sq_nonneg _) ⟨x,mem_univ _,pow_pos (hφ x) _⟩
  have hRow (x : V) : ∑ y,P x y=1 := by
    unfold P forestPerronTransition
    rw [←sum_div,hev]
    exact div_self (mul_ne_zero hLam.ne' (hφ x).ne')
  have hRev (x y : V) : w x*P x y=w y*P y x := by
    unfold w P forestPerronMass forestPerronTransition
    rw [hSym y x]
    field_simp [hLam.ne',(hφ x).ne',(hφ y).ne',hS.ne']
    ring
  refine ⟨fun x y=>div_nonneg (mul_nonneg (hA x y) (hφ y).le)
    (mul_nonneg hLam.le (hφ x).le), hRow,hRev,?_,?_,?_⟩
  · intro y
    change (∑ x,w x*P x y)=w y
    calc
      _=∑ x,w y*P y x := sum_congr rfl (fun x _=>hRev x y)
      _=_ := by rw [←mul_sum,hRow,mul_one]
  · intro x
    exact div_pos (pow_pos (hφ x) _) hS
  · unfold forestPerronMass
    rw [←sum_div,div_self hS.ne']

omit [Fintype V] [DecidableEq V] in
theorem forest_perron_transition_cap (A : V→V→ℝ) (lam L U : ℝ) (φ : V→ℝ)
    (hLam : 0<lam) (hL : 0<L) (hA : ∀ x y,A x y≤1)
    (hφ : ∀ x,L≤φ x ∧ φ x≤U) :
    ∀ x y,forestPerronTransition A lam φ x y≤U/(lam*L) := by
  intro x y
  have hy : 0<φ y := hL.trans_le (hφ y).1
  have hU : 0<U := hy.trans_le (hφ y).2
  unfold forestPerronTransition
  calc
    _ ≤ U/(lam*φ x) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hLam.le (hL.trans_le (hφ x).1).le)
      exact ((mul_le_mul_of_nonneg_right (hA x y) hy.le).trans (by simpa using (hφ y).2))
    _ ≤ _ := div_le_div_of_nonneg_left hU.le (mul_pos hLam hL)
      (mul_le_mul_of_nonneg_left (hφ x).1 hLam.le)

omit [Fintype V] [DecidableEq V] in
theorem forest_perron_cycle_weight {n : ℕ} [NeZero n] (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ)
    (hLam : lam≠0) (hφ : ∀ x,φ x≠0) (g : Fin n→V) :
    forestCyclicTapeWeight A g=
      lam^n*forestCyclicTapeWeight (forestPerronTransition A lam φ) g := by
  have hSucc : (∏ i : Fin n,φ (g (i+1)))=∏ i : Fin n,φ (g i) := by
    exact Equiv.prod_comp (Equiv.addRight (1:Fin n)) (fun i=>φ (g i))
  unfold forestCyclicTapeWeight forestPerronTransition
  rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib,hSucc,prod_const,card_univ,Fintype.card_fin]
  field_simp [hLam,prod_ne_zero_iff.mpr (fun i _=>hφ (g i))]
  ring

theorem forest_perron_injective_cycle_weight {n : ℕ} [NeZero n] (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ)
    (hLam : lam≠0) (hφ : ∀ x,φ x≠0) :
    forestInjectiveCycleWeight (n:=n) A=
      lam^n*forestInjectiveCycleWeight (n:=n) (forestPerronTransition A lam φ) := by
  unfold forestInjectiveCycleWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  by_cases hg : Function.Injective g
  · simp only [if_pos hg]
    exact forest_perron_cycle_weight A lam φ hLam hφ g
  · simp [hg]

#print axioms forest_perron_injective_cycle_weight
end
end JSP960.CriticalQuery.FixedSample

