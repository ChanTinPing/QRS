module

public import CriticalQueryTrueResidualForestNativeWeightedCycle
public import CriticalQueryTrueResidualForestRetainedCycleExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem forest_perron_retained_ring_relative
    (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ) (b δ : ℝ)
    (hLam : 0<lam) (hφ : ∀ x,0<φ x)
    (hA : ∀ x y,0≤A x y) (hs : ∀ x y,A x y=A y x)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hb : 0≤b) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hB : ∀ x y,forestPerronTransition A lam φ x y≤b)
    (hL2 : ∀ f : V→ℝ,(∑ x,forestPerronMass φ x*
      (forestKernelApply univ (fun a b=>forestPerronTransition A lam φ a b-forestPerronMass φ b) f x)^2)≤
      δ*(∑ x,forestPerronMass φ x*(f x)^2))
    (m k : ℕ) (hm : m+1≤k) (hk : k≤Fintype.card V) :
    let n := m+1
    let p := (((k.descFactorial n:ℕ):ℝ)/((Fintype.card V).descFactorial n:ℝ))
    let E := (Fintype.card V:ℝ)*Real.sqrt (δ^n)+
      (n:ℝ)^2*(b*(1+(Fintype.card V:ℝ)*Real.sqrt (δ^(n/2))))
    |sliceMean (univ:Finset V) k (fun S=>∑ g : (Fin n→V),
      if Function.Injective g ∧ (univ.image g)⊆S then forestCyclicTapeWeight A g else 0) -
        p*lam^n| ≤ p*lam^n*E := by
  dsimp only
  rw [forest_slice_injective_cycle_exact_weight A (m+1) k hm hk]
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤((k.descFactorial (m+1):ℕ):ℝ)/
    ((Fintype.card V).descFactorial (m+1):ℝ))]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := forest_perron_weighted_cycle_estimate A lam φ b δ hLam hφ hA hs hev hb hδ hδ1 hB hL2 m
  dsimp only at h
  have hp : 0<lam^(m+1) := pow_pos hLam _
  have he : forestInjectiveCycleWeight (n:=m+1) A-lam^(m+1) =
      (forestInjectiveCycleWeight (n:=m+1) A/lam^(m+1)-1)*lam^(m+1) := by
    field_simp [hp.ne']
  rw [he,abs_mul,abs_of_pos hp,mul_comm (lam^(m+1)) _]
  exact mul_le_mul_of_nonneg_right h hp.le

#print axioms forest_perron_retained_ring_relative
end
end JSP960.CriticalQuery.FixedSample
