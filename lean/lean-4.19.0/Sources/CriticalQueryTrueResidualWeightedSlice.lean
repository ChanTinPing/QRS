module

public import CriticalQueryTrueFactorialMoments
public import CriticalQueryTrueResidualHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Positive weighted products of distinct selected labels in an exact
slice are no larger than independent Bernoulli site products at the
same, or any larger, retention rate. No switching independence. -/
theorem residual_weighted_fixed_slice_product_le (U B : Finset V) (k : ℕ)
    (hB : B⊆U) (hk : k≤U.card) (f : V→ℝ) (hf : ∀ x,0≤f x)
    (p : ℝ) (hp : (k:ℝ)/U.card≤p) :
    sliceMean U k (fun S=>∏ x∈S∩B,(1+f x))≤∏ x∈B,(1+p*f x) := by
  classical
  have hp0 : 0≤p := (by positivity : 0≤(k:ℝ)/U.card).trans hp
  have hExpand (S : Finset V) :
      (∏ x∈S∩B,(1+f x))=
        ∑ A∈B.powerset,(∏ x∈A,f x)*(if A⊆S then (1:ℝ) else 0) := by
    rw [show (∏ x∈S∩B,(1+f x))=(∏ x∈S∩B,(f x+1)) from prod_congr rfl (fun x _=>add_comm 1 (f x))]
    rw [prod_add]
    simp only [prod_const_one,mul_one]
    have hEq : (S∩B).powerset=B.powerset.filter (fun A=>A⊆S) := by
      ext A
      simp only [mem_powerset,mem_filter,subset_inter_iff, and_comm]
    rw [hEq,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : A⊆S <;> simp [h]
  simp_rw [hExpand]
  rw [sliceMean_sum]
  simp_rw [sliceMean_smul]
  have hProd : (∏ x∈B,(1+p*f x))=
      ∑ A∈B.powerset,(∏ x∈A,f x)*p^A.card := by
    rw [show (∏ x∈B,(1+p*f x))=(∏ x∈B,(p*f x+1)) from prod_congr rfl (fun x _=>add_comm 1 (p*f x))]
    rw [prod_add]
    simp only [prod_const_one,mul_one,prod_mul_distrib,prod_const]
    exact sum_congr rfl (fun _ _=>mul_comm _ _)
  rw [hProd]
  apply sum_le_sum
  intro A hA
  have ha := all_positive_slice_le A U k ((mem_powerset.mp hA).trans hB) hk
  exact mul_le_mul_of_nonneg_left (ha.trans (pow_le_pow_left₀ (by positivity) hp _))
    (prod_nonneg (fun x _=>hf x))

theorem real_FIFO_weighted_birth_posterior
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (r : ℕ)
    (ys : List (Observation V)) (hF : feasible R r ys)
    (hE : sliceMean R r (eagerWeight (fun _=>1) ys)≠0)
    (x : V) (f : V→ℝ) (hf : ∀ u,0≤f u) (p : ℝ)
    (hk : (traceCursor R r ys).2≤(traceCursor R r ys).1.card)
    (hp : ((traceCursor R r ys).2:ℝ)/(traceCursor R r ys).1.card≤p) :
    let U := (traceCursor R r ys).1
    let g := fun S=>∏ z∈children G x U S,(1+f z)
    sliceMean R r (eagerWeight g ys)/sliceMean R r (eagerWeight (fun _=>1) ys)≤
      ∏ z∈hostHits G x U,(1+p*f z) := by
  dsimp only
  rw [eager_posterior _ R r ys hF hE]
  exact residual_weighted_fixed_slice_product_le _ _ _ (filter_subset _ _) hk f hf p hp

end
end JSP960.CriticalQuery.FixedSample
