module

public import CriticalQueryActualLateNativeCyclicIntensityWindow
public import CriticalQueryTrueResidualForestNativeEarWeight
public import CriticalQueryTrueResidualForestNativeRingHost
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_perron_all_returns_from_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTF : NoTriangle G)
    (D X lam : ℝ) (hD : 0≤D) (hX : 0≤X) (hl : 0<lam)
    (hDeg : ∀x,degreeReal G x≤D) (hP3 : ∀x y,residualSimpleThreePaths G x y≤X)
    (φ : V→ℝ) (hφ : ∀x,1/2≤φ x∧φ x≤2)
    (he : ∀ x,(∑ y,forestAdjMatrix G x y*φ y)=lam*φ x) :
    let P := forestPerronTransition (forestAdjMatrix G) lam φ
    ∀ x y : V,∀ l≥3,forestKernelIterate univ P (forestPointAtom y) l x≤4*(X+2*D)/lam^3 := by
  intro P
  have hP : ∀ x y,0≤P x y := by
    intro x y
    have hx : 0<φ x := by linarith only [(hφ x).1]
    have hy : 0<φ y := by linarith only [(hφ y).1]
    change 0≤forestAdjMatrix G x y*φ y/(lam*φ x)
    exact div_nonneg (mul_nonneg (by unfold forestAdjMatrix; split <;> positivity) hy.le) (mul_pos hl hx).le
  have hSt (x : V) : ∑ y,P x y=1 := by
    unfold P forestPerronTransition
    rw [←sum_div,he]
    exact div_self (mul_ne_zero hl.ne' (by linarith only [(hφ x).1]))
  have hBase (x y : V) :
      forestKernelIterate univ P (forestPointAtom y) 3 x≤4*(X+2*D)/lam^3 := by
    have hThree (x y : V) : forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 3 x≤X+2*D := by
      rw [forest_adj_kernel_pow_three_eq]
      refine (residualThreeWalks_simple_bound G hTF y x).trans ?_
      split
      · linarith only [hP3 y x,hDeg y,hDeg x]
      · linarith only [hP3 y x,hD]
    have hp (x : V) : 0<φ x := by linarith only [(hφ x).1]
    change forestKernelIterate univ (forestPerronTransition (forestAdjMatrix G) lam φ)
      (forestPointAtom y) 3 x≤_
    rw [forest_perron_atom_exact _ _ _ hl.ne' (fun x=>(hp x).ne')]
    apply (div_le_iff₀ (mul_pos (pow_pos hl _) (hp x))).mpr
    have hw := mul_le_mul_of_nonneg_left (hThree x y) (hp y).le
    have hz := mul_le_mul_of_nonneg_right (show φ y≤4*φ x by linarith only [(hφ y).2,(hφ x).1])
      (show 0≤X+2*D by positivity)
    refine hw.trans (hz.trans_eq ?_)
    field_simp [pow_ne_zero 3 hl.ne']
    ring
  have h (l : ℕ) (x y : V) : forestKernelIterate univ P (forestPointAtom y) (l+3) x≤4*(X+2*D)/lam^3 := by
    induction l generalizing x with
    | zero => exact hBase x y
    | succ l ih =>
      change (∑ z,P x z*forestKernelIterate univ P (forestPointAtom y) (l+3) z)≤_
      exact (sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (ih z) (hP x z))).trans_eq
        (by rw [←sum_mul,hSt,one_mul])
  intro x y l hl3
  simpa only [Nat.sub_add_cancel hl3] using h (l-3) x y

#print axioms native_perron_all_returns_from_three
end
end JSP960.CriticalQuery.FixedSample

