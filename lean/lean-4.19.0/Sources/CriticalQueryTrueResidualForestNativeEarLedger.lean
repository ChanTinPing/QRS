module

public import CriticalQueryTrueResidualForestNativeEarWeight
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem forest_ordered_ear_words_mass (w : E→ℝ) (k : ℕ) :
    (∑ e : (Fin k→E×Bool),∏ i,w (e i).1)=(2*(∑ x,w x))^k := by
  rw [←Fintype.piFinset_univ,sum_prod_piFinset (univ : Finset (E×Bool)) (fun (_ : Fin k) p=>w p.1)]
  have h : (∑ p : E×Bool,w p.1)=2*(∑ x,w x) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp_rw [←two_mul,←mul_sum]
  simp only [h,prod_const,card_univ,Fintype.card_fin]

theorem forest_injective_ear_weight_budget {C : Type*} [Fintype C] [DecidableEq C]
    (w : E→ℝ) (hw : ∀ x,0≤w x) (k : ℕ) (S : Finset C)
    (a : C→Fin k→E×Bool) (hI : Set.InjOn a (↑S:Set C))
    (f : C→ℝ) (hf : ∀ c∈S,f c=∏ i,w (a c i).1) :
    (∑ c∈S,f c)≤(2*(∑ x,w x))^k := by
  rw [←forest_ordered_ear_words_mass w k]
  have he : (∑ c∈S,f c)=∑ b∈S.image a,∏ i,w (b i).1 := by
    rw [sum_image hI]
    exact sum_congr rfl hf
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>prod_nonneg (fun _ _=>hw _))

theorem forest_repeated_ear_budget (L : ℕ) (W : ℝ)
    (hW : 0≤W) (hW1 : 2*W<1) (f : ℕ→ℝ)
    (hf : ∀ k∈range L,f (k+1)≤(2*W)^(k+1)) :
    ∑ k∈range L,f (k+1)≤(2*W)/(1-2*W) := by
  refine (sum_le_sum hf).trans ?_
  simp_rw [pow_succ',←mul_sum]
  have H := forest_cycle_geometric_sum (2*W) (by positivity) hW1 L
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (show 0≤2*W by positivity)

#print axioms forest_injective_ear_weight_budget
end
end JSP960.CriticalQuery.FixedSample
