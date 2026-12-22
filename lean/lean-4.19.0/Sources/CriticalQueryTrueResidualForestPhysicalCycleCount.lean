module

public import CriticalQueryTrueResidualForestCyclicInjectiveWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestInjectiveCycleWeight {n : ℕ} [NeZero n] (A : V→V→ℝ) : ℝ :=
  ∑ g : (Fin n→V),if Function.Injective g then forestCyclicTapeWeight A g else 0

theorem forest_cycle_weight_degree_sandwich
    {n : ℕ} [NeZero n] (A P : V→V→ℝ) (d : V→ℝ) (lo hi : ℝ)
    (hP : ∀ x y,0≤P x y) (hlo : 0≤lo)
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hA : ∀ x y,A x y=d x*P x y) :
    lo^n*forestInjectiveCycleWeight (n:=n) P≤forestInjectiveCycleWeight (n:=n) A ∧
      forestInjectiveCycleWeight (n:=n) A≤hi^n*forestInjectiveCycleWeight (n:=n) P := by
  classical
  have hWt (g : Fin n→V) : forestCyclicTapeWeight A g=
      (∏ i : Fin n,d (g i))*forestCyclicTapeWeight P g := by
    unfold forestCyclicTapeWeight
    rw [←prod_mul_distrib]
    exact prod_congr rfl (fun i _=>hA _ _)
  have hLo (g : Fin n→V) : lo^n≤∏ i : Fin n,d (g i) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s:=(univ:Finset (Fin n))) (f:=fun _=>lo) (g:=fun i=>d (g i))
        (fun _ _=>hlo) (fun i _=>(hd (g i)).1))
  have hHi (g : Fin n→V) : (∏ i : Fin n,d (g i))≤hi^n := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod₀ (s:=(univ:Finset (Fin n))) (f:=fun i=>d (g i)) (g:=fun _=>hi)
        (fun i _=>hlo.trans (hd (g i)).1) (fun i _=>(hd (g i)).2))
  have hW (g : Fin n→V) : 0≤forestCyclicTapeWeight P g := prod_nonneg (fun i _=>hP _ _)
  constructor
  · unfold forestInjectiveCycleWeight
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    by_cases hg : Function.Injective g
    · rw [ite_eq_left hg,ite_eq_left hg,hWt]
      exact mul_le_mul_of_nonneg_right (hLo _) (hW _)
    · rw [ite_eq_right hg,ite_eq_right hg,mul_zero]
  · unfold forestInjectiveCycleWeight
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    by_cases hg : Function.Injective g
    · rw [ite_eq_left hg,ite_eq_left hg,hWt]
      exact mul_le_mul_of_nonneg_right (hHi _) (hW _)
    · rw [ite_eq_right hg,ite_eq_right hg,mul_zero]

theorem forest_relative_growing_cycle_count
    (A P : V→V→ℝ) (w d : V→ℝ) (lo hi b δ : ℝ)
    (hlo : 0≤lo) (hhi : 0≤hi) (hδ0 : 0≤δ) (hδ1 : δ≤1) (hb : 0≤b)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2))
    (hd : ∀ x,lo≤d x ∧ d x≤hi) (hA : ∀ x y,A x y=d x*P x y)
    (m : ℕ) :
    let n := m+1
    let E := (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))
    lo^n*(1-E)≤forestInjectiveCycleWeight (n:=n) A ∧
      forestInjectiveCycleWeight (n:=n) A≤hi^n*(1+E) := by
  dsimp only
  have h := forest_injective_cycle_weight_estimate P w b δ hδ0 hδ1 hb hP hCap hRow hStat hw hwt hL2 m
  change |forestInjectiveCycleWeight (n:=m+1) P-1|≤_ at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hS := forest_cycle_weight_degree_sandwich (n:=m+1) A P d lo hi hP hlo hd hA
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [hl]) (pow_nonneg hlo _)).trans hS.1,
    hS.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hu]) (pow_nonneg hhi _))⟩

end
end JSP960.CriticalQuery.FixedSample

