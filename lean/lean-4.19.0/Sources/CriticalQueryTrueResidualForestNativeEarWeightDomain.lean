module

public import CriticalQueryTrueResidualForestNativeEarPhysicalChart
public import CriticalQueryTrueResidualForestNativeEarLedger
public import CriticalQueryTrueResidualForestNativeEarWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev ForestBoundedEar (V : Type*) (n M : ℕ) :=
  Fin n×Fin n×(Σ j : Fin M, Fin j.val→V)

def forestActualEarWeight {n M : ℕ} (A : V→V→ℝ) (e : Fin n→V)
    (q : ℝ) (s : ForestBoundedEar V n M) : ℝ :=
  if s.2.2.1.val=0 ∨ (s.2.2.1.val=1 ∧ s.1=s.2.1) then 0 else
    q^s.2.2.1.val * forestOpenTapeWeight A s.2.2.1.val (e s.1) (e s.2.1) s.2.2.2

omit [Fintype V] [DecidableEq V] in
theorem forest_open_tape_weight_nonneg (A : V→V→ℝ) (hA : ∀x y,0≤A x y) (j : ℕ)
    (x y : V) (f : Fin j→V) :
    0≤forestOpenTapeWeight A j x y f := by
  induction j generalizing x with
  | zero => exact hA _ _
  | succ j ih => exact mul_nonneg (hA _ _) (ih _ _)

theorem forest_physical_ear_weights_sum {n M : ℕ} (A : V→V→ℝ) (e : Fin n→V)
    (q B C nu : ℝ) (hq : 0≤q) (hB : 0≤B) (hC : 0≤C) (hν : 0≤nu) (hν1 : nu<1)
    (hShort : ∀ x y : Fin n,x≠y→forestKernelIterate univ A (forestPointAtom (e y)) 2 (e x)≤B)
    (hLong : ∀ x y : Fin n,∀ j≥2,
      q^j*forestKernelIterate univ A (forestPointAtom (e y)) (j+1) (e x)≤C*nu^(j+1)) :
    (∑ s : ForestBoundedEar V n M,forestActualEarWeight A e q s)≤
      (n:ℝ)^2*(q*B+C/(1-nu)) := by
  unfold ForestBoundedEar
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  have h (x y : Fin n) :
      (∑ j : Fin M,∑ f : Fin j.val→V,forestActualEarWeight A e q (x,y,⟨j,f⟩))≤q*B+C/(1-nu) := by
    have hh (j : Fin M) :
        (∑ f : Fin j.val→V,forestActualEarWeight A e q (x,y,⟨j,f⟩))≤
          (if j.val=1 then q*B else 0)+C*nu^j.val := by
      by_cases h0 : j.val=0
      · simp [forestActualEarWeight,h0,hC]
      by_cases h1 : j.val=1
      · by_cases hxy : x=y
        · simp [forestActualEarWeight,h1,hxy]
          positivity
        · simp only [forestActualEarWeight,h0,h1,hxy,false_and,or_false,if_false]
          norm_num only [Nat.one_ne_zero,true_and,and_false,or_self,if_true,if_false,pow_one]
          rw [←mul_sum,forest_open_tape_expectation,h1]
          exact (mul_le_mul_of_nonneg_left (hShort x y hxy) hq).trans (le_add_of_nonneg_right (by positivity))
      · simp only [forestActualEarWeight,h0,h1,false_and,or_false,if_false,zero_add]
        rw [←mul_sum,forest_open_tape_expectation]
        refine (hLong x y j.val (by omega)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hν hν1.le (by omega)) hC
    refine (sum_le_sum (fun j _=>hh j)).trans ?_
    rw [sum_add_distrib,←mul_sum]
    have hi : (∑ j : Fin M,if j.val=1 then q*B else 0)≤q*B := by
      by_cases h1 : 1<M
      · let t : Fin M := ⟨1,h1⟩
        have he (j : Fin M) : j.val=1↔j=t := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
        simp only [he,sum_ite_eq',mem_univ,if_true,le_refl]
      · have hJ (j : Fin M) : j.val≠1 := by have := j.isLt; omega
        simp [hJ]
        exact mul_nonneg hq hB
    have hνSum : (∑ j : Fin M,nu^j.val)≤1/(1-nu) := by
      rw [Fin.sum_univ_eq_sum_range]
      exact forest_cycle_geometric_sum _ hν hν1 M
    simpa only [mul_one_div] using add_le_add hi (mul_le_mul_of_nonneg_left hνSum hC)
  refine (sum_le_sum (fun x _=>sum_le_sum (fun y _=>h x y))).trans_eq ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,pow_two,mul_assoc]

#print axioms forest_physical_ear_weights_sum
end
end JSP960.CriticalQuery.FixedSample
