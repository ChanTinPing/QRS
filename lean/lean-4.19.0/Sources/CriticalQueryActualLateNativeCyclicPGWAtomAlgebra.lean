module

public import CriticalQueryTrueResidualForestNativeCorePlantedPoissonReference
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Poissonization
open scoped Classical
noncomputable section

/-- Exact joint mass for one specified subset given a fresh Poisson offspring
count and a uniform choice among remaining subsets of that size. -/
theorem native_cyclic_pgw_single_labelled_batch (K j : ℕ) (hj : j≤K)
    (μ : ℝ) (hμ : 0≤μ) (W : ℕ) (hW : j<W) :
    (window μ hμ W).mass (some ⟨j,hW⟩)/(K.choose j:ℝ)=
      Real.exp (-μ)*μ^j/(K.descFactorial j:ℝ) := by
  have hFact : 0<(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hChoose : 0<(K.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hCard : (K.descFactorial j:ℝ)=(j.factorial:ℝ)*(K.choose j:ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose K j
  change Real.exp (-μ)*μ^j/(j.factorial:ℝ)/(K.choose j:ℝ)=_
  rw [hCard]
  field_simp

/-- Ordered child batches without replacement. The likelihood only depends
on the total new labels and the number of queried parents, not on order or shape. -/
def nativeCyclicBatchWeight (μ : ℝ) : ℕ→List ℕ→ℝ
  | _,[]=>1
  | K,j::js=> (Real.exp (-μ)*μ^j/(K.descFactorial j:ℝ))*nativeCyclicBatchWeight μ (K-j) js

theorem native_cyclic_pgw_batch_telescope (μ : ℝ) (K : ℕ) (js : List ℕ)
    (h : js.sum≤K) :
    nativeCyclicBatchWeight μ K js =
      (Real.exp (-μ))^js.length*μ^js.sum/(K.descFactorial js.sum:ℝ) := by
  induction js generalizing K with
  | nil => simp [nativeCyclicBatchWeight]
  | cons j js ih =>
    have hsum : j+js.sum≤K := h
    have hj : j≤K := by omega
    have hjs : js.sum≤K-j := by omega
    have hProd : ((K-j).descFactorial js.sum:ℝ)*(K.descFactorial j:ℝ)=
        (K.descFactorial (j+js.sum):ℝ) := by
      exact_mod_cast (show (K-j).descFactorial js.sum*K.descFactorial j=K.descFactorial (j+js.sum) from by
        simpa only [Nat.add_sub_cancel_left] using
          (Nat.descFactorial_mul_descFactorial (n:=K) (k:=j) (m:=j+js.sum) (by omega)))
    rw [nativeCyclicBatchWeight,ih _ hjs,List.length_cons,List.sum_cons,pow_succ,pow_add,←hProd]
    rw [div_mul_div_comm,mul_comm ((K-j).descFactorial js.sum:ℝ)]
    congr 1
    ring

theorem native_cyclic_pgw_seed_and_tree_weight (μ : ℝ) (r t : ℕ) (js : List ℕ)
    (h : t+js.sum≤r) :
    (μ^t/(r.descFactorial t:ℝ))*nativeCyclicBatchWeight μ (r-t) js =
      (Real.exp (-μ))^js.length*μ^(t+js.sum)/(r.descFactorial (t+js.sum):ℝ) := by
  have hsum : js.sum≤r-t := by omega
  have hp : ((r-t).descFactorial js.sum:ℝ)*(r.descFactorial t:ℝ)=
      (r.descFactorial (t+js.sum):ℝ) := by
    exact_mod_cast (show (r-t).descFactorial js.sum*r.descFactorial t=r.descFactorial (t+js.sum) from by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.descFactorial_mul_descFactorial (n:=r) (k:=t) (m:=t+js.sum) (by omega)))
  rw [native_cyclic_pgw_batch_telescope μ _ _ hsum,pow_add,←hp, div_mul_div_comm,
    mul_comm ((r-t).descFactorial js.sum:ℝ)]
  congr 1
  ring

#print axioms native_cyclic_pgw_single_labelled_batch
#print axioms native_cyclic_pgw_batch_telescope
#print axioms native_cyclic_pgw_seed_and_tree_weight
end
end JSP960.CriticalQuery.FixedSample

