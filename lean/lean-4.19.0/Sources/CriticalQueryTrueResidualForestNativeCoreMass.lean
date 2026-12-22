module

public import CriticalQueryTrueResidualForestNativeRootedCore
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_cycle_support_count_trace (G : SimpleGraph V) (S : Finset (Finset V))
    (hG : ∀ D∈S,forestCycleSupport G D) (m : ℕ) :
    ((m+1:ℕ):ℝ)*((S.filter (fun D=>D.card=m+1)).card:ℝ)≤
      forestWalkTrace univ (forestAdjMatrix G) (m+1) := by
  let F := S.filter (fun D=>D.card=m+1)
  have h (x : V) :
      (((F.filter (fun D=>x∈D)).card:ℝ))≤
        forestCyclicRootMass (n:=m+1) (forestAdjMatrix G) x := by
    unfold F
    rw [filter_filter]
    exact forest_root_cycle_support_mass G S hG x m
  have hs : (∑ x : V,((F.filter (fun D=>x∈D)).card:ℝ))=
      ((m+1:ℕ):ℝ)*(F.card:ℝ) := by
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
    calc
      _ = ∑ D∈F,((D.card:ℕ):ℝ) := by
        apply sum_congr rfl
        intro D hD
        rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
      _ = _ := by
        have he (D : Finset V) (hD : D∈F) : (D.card:ℝ)=((m+1:ℕ):ℝ) := by
          exact_mod_cast (mem_filter.mp hD).2
        rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_comm]
  change ((m+1:ℕ):ℝ)*(F.card:ℝ)≤_
  rw [←hs,forestWalkTrace]
  simp_rw [←forest_cyclic_root_mass_eq_return]
  exact sum_le_sum (fun x _=>h x)

theorem forest_perron_root_mass_exact (A : V→V→ℝ) (lam : ℝ) (ψ : V→ℝ)
    (hLam : lam≠0) (hψ : ∀ x,ψ x≠0) (m : ℕ) (x : V) :
    forestCyclicRootMass (n:=m+1) A x=
      lam^(m+1)*forestKernelIterate univ (forestPerronTransition A lam ψ) (forestPointAtom x) (m+1) x := by
  rw [←forest_cyclic_root_mass_eq_return]
  unfold forestCyclicRootMass
  rw [mul_sum]
  exact sum_congr rfl (fun f _=>by
    by_cases h : f 0=x
    · rw [ite_eq_left h,ite_eq_left h,forest_perron_cycle_weight A lam ψ hLam hψ]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero])

theorem forest_cycle_support_uniform_root_weight (G : SimpleGraph V) (S : Finset (Finset V))
    (hG : ∀ D∈S,forestCycleSupport G D) (q lam : ℝ) (ψ : V→ℝ)
    (hq : 0≤q) (hLam : lam≠0) (hψ : ∀ x,ψ x≠0)
    (m : ℕ) (x : V) :
    q^(m+1)*(((S.filter (fun D=>D.card=m+1 ∧ x∈D)).card:ℝ))≤
      (q*lam)^(m+1)*forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam ψ)
        (forestPointAtom x) (m+1) x := by
  have h := mul_le_mul_of_nonneg_left (forest_root_cycle_support_mass G S hG x m) (pow_nonneg hq (m+1))
  rw [forest_perron_root_mass_exact _ lam ψ hLam hψ,←mul_assoc,←mul_pow] at h
  exact h

#print axioms forest_cycle_support_count_trace
#print axioms forest_cycle_support_uniform_root_weight
end
end JSP960.CriticalQuery.FixedSample
