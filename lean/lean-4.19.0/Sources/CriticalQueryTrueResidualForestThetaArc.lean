module

public import CriticalQueryTrueResidualForestCyclicChordKernel
public import CriticalQueryTrueResidualForestCyclicRootReturn
public import CriticalQueryTrueResidualForestPhysicalCycleCount
public import CriticalQueryTrueResidualForestCycleTrace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestThetaPhysicalWeight {n : ℕ} [NeZero n] (A : V→V→ℝ)
    (a b : Fin n) (j : ℕ) : ℝ :=
  ∑ g : (Fin n→V),if Function.Injective g then forestCyclicTapeWeight A g*
    (∑ h : (Fin j→V),if (List.ofFn g++List.ofFn h).Nodup then
      forestOpenTapeWeight A j (g a) (g b) h else 0) else 0

omit [Fintype V] [DecidableEq V] in
theorem forest_open_tape_nonneg
    (A : V→V→ℝ) (hA : ∀ x y,0≤A x y) (j : ℕ) (x y : V) (g : Fin j→V) :
    0≤forestOpenTapeWeight A j x y g := by
  induction j generalizing x with
  | zero => exact hA _ _
  | succ j ih => exact mul_nonneg (hA _ _) (ih _ _)

theorem forest_theta_physical_long_arc {n : ℕ} [NeZero n]
    (A P : V→V→ℝ) (w : V→ℝ) (D δ R v : ℝ) (hD : 0≤D) (hδ : 0≤δ)
    (hA : ∀ x y,0≤A x y) (hP : ∀ x y,0≤P x y) (hAP : ∀ x y,A x y≤D*P x y)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1) (hwR : ∀ x y,w x/w y≤R) (hwv : ∀ x,w x≤v)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) (a b : Fin n) (j : ℕ) :
    forestThetaPhysicalWeight A a b j≤
      forestInjectiveCycleWeight (n:=n) A * (D^(j+1)*(v+Real.sqrt (δ^(j+1)*R))) := by
  classical
  let cap := D^(j+1)*(v+Real.sqrt (δ^(j+1)*R))
  have hK (x y : V) : forestKernelIterate univ P (forestPointAtom y) (j+1) x≤
        v+Real.sqrt (δ^(j+1)*R) := by
    have h := forest_kernel_pointwise_mix P w δ hδ hRow hStat hw hwt hL2 (j+1) x y
    have hE : Real.sqrt (δ^(j+1)*w y/w x)≤Real.sqrt (δ^(j+1)*R) := by
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hwR y x) (pow_nonneg hδ _)
    linarith only [(abs_le.mp (h.trans hE)).2,hwv y]
  have hPath (g : Fin n→V) :
      (∑ h : (Fin j→V),if (List.ofFn g++List.ofFn h).Nodup then
        forestOpenTapeWeight A j (g a) (g b) h else 0)≤cap := by
    calc
      _ ≤ ∑ h : (Fin j→V),forestOpenTapeWeight A j (g a) (g b) h := by
        apply sum_le_sum
        intro h _
        split
        · exact le_rfl
        · exact forest_open_tape_nonneg A hA _ _ _ _
      _ = forestKernelIterate univ A (forestPointAtom (g b)) (j+1) (g a) :=
        forest_open_tape_expectation A _ _ _
      _ ≤ D^(j+1)*forestKernelIterate univ P (forestPointAtom (g b)) (j+1) (g a) :=
        (forest_kernel_iterate_majorant univ A P D hD (fun x _ y _=>hA x y)
          (fun x _ y _=>hP x y) (fun x _ y _=>hAP x y) _
          (fun x _=>by unfold forestPointAtom; split <;> norm_num) (j+1) _ (mem_univ _)).2.2
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK _ _) (pow_nonneg hD _)
  unfold forestThetaPhysicalWeight forestInjectiveCycleWeight
  rw [sum_mul]
  apply sum_le_sum
  intro g _
  by_cases hg : Function.Injective g
  · rw [ite_eq_left hg,ite_eq_left hg]
    exact mul_le_mul_of_nonneg_left (hPath g) (prod_nonneg (fun i _=>hA _ _))
  · rw [ite_eq_right hg,ite_eq_right hg,zero_mul]

end
end JSP960.CriticalQuery.FixedSample

