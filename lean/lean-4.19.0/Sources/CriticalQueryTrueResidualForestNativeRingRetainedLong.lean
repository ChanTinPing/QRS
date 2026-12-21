module

public import CriticalQueryTrueResidualForestNativeRingIntensity
public import CriticalQueryTrueResidualForestNativeRingPhysicalTrace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_perron_retained_long_ring_intensity
    (A : V→V→ℝ) (lam : ℝ) (φ : V→ℝ) (b δ E : ℝ)
    (hLam : 0<lam) (hφ : ∀ x,0<φ x)
    (hA : ∀ x y,0≤A x y) (hs : ∀ x y,A x y=A y x)
    (hev : ∀ x,(∑ y,A x y*φ y)=lam*φ x)
    (hb : 0≤b) (hδ : 0≤δ) (hδ1 : δ≤1) (hE : 0≤E)
    (hB : ∀ x y,forestPerronTransition A lam φ x y≤b)
    (hL2 : ∀ f : V→ℝ,(∑ x,forestPerronMass φ x*
      (forestKernelApply univ (fun a b=>forestPerronTransition A lam φ a b-forestPerronMass φ b) f x)^2)≤
      δ*(∑ x,forestPerronMass φ x*(f x)^2))
    (hSix : forestWalkTrace univ (forestPerronTransition A lam φ) 6-1≤E)
    (m k : ℕ) (hm0 : 12≤m+1) (hm : m+1≤k) (hk : k≤Fintype.card V) :
    let n := m+1
    let z := (k:ℝ)*lam/(Fintype.card V:ℝ)
    |sliceMean (univ:Finset V) k (fun S=>∑ g : (Fin n→V),
      if Function.Injective g ∧ (univ.image g)⊆S then forestCyclicTapeWeight A g else 0) -
        z^n| ≤ (Real.sqrt (δ^(n-6))*E+(b*(1+E)+(1:ℝ)/k)*(n:ℝ)^2)*z^n := by
  dsimp only
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hP,hRow,hDB,hStat,hw,hwt⟩ := forest_perron_transition_good A lam φ hA hs hLam hφ hev
  have h := forest_reversible_large_cycle_relative _ _ b δ E hδ hδ1 hb hE hP hB hRow hStat hw hwt hDB hL2 hSix m hm0
  have hZ : |forestInjectiveCycleWeight (n:=m+1) A-lam^(m+1)|≤
      lam^(m+1)*(Real.sqrt (δ^(m+1-6))*E+(m+1:ℕ)^2*(b*(1+E))) := by
    rw [forest_perron_injective_cycle_weight _ _ _ hLam.ne' (fun x=>(hφ x).ne')]
    rw [show ∀ x y : ℝ,x*y-x=x*(y-1) from fun x y=>by ring,abs_mul,
      abs_of_nonneg (pow_nonneg hLam.le _)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hLam.le _)
  rw [forest_slice_injective_cycle_exact_weight A (m+1) k hm hk]
  have hr := forest_retained_ring_calibration (Fintype.card V) k (m+1)
    (forestInjectiveCycleWeight (n:=m+1) A) lam _ (by omega) (by omega) hm hk hLam.le
    (by positivity) hZ
  dsimp only at hr
  refine hr.trans_eq ?_
  ring

#print axioms forest_perron_retained_long_ring_intensity
end
end JSP960.CriticalQuery.FixedSample
