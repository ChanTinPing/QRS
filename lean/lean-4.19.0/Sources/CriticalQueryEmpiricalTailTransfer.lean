module

public import CriticalQueryRareActiveTail
public import CriticalQueryTrueTimestamp
@[expose] public section

/-!
# Empirical tail transfer to an adaptively selected set of processed labels
No independence between the exploration and ambient degree field is
claimed. The processed labels are a small subset of the original true
uniform sample, so truncation and one-label sampling suffice.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

def topTail (f : V→ℝ) (t : ℝ) (x : V) : ℝ := if t<f x then f x else 0

omit [DecidableEq V] in
theorem tail_subset_splitting (f : V→ℝ) (h : ∀ x,0≤f x) (t : ℝ) (ht : 0≤t)
    (S D : Finset V) (hD : D⊆S) (K : ℕ) (hK : D.card≤K) :
    (∑ x∈D,f x)≤t*(K:ℝ)+∑ x∈S,topTail f t x := by
  have he (x : V) : f x≤t+topTail f t x := by
    unfold topTail
    split
    · linarith
    · linarith
  have hn (x : V) : 0≤topTail f t x := by unfold topTail; split; exact h _; exact le_rfl
  calc
    _ ≤ ∑ x∈D,(t+topTail f t x) := sum_le_sum fun x _=>he x
    _ = _ + _ := sum_add_distrib
    _ = t*(D.card:ℝ)+∑ x∈D,topTail f t x := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hK) ht)
      (sum_le_sum_of_subset_of_nonneg hD fun x _ _=>hn x)

theorem weighted_sample_expectation (P : Finset V) (r : ℕ) (hr : r≤P.card) (f : V→ℝ) :
    sliceMean P r (fun S => ∑ x∈P,indicator S x*f x) =
      ((r:ℝ)/P.card)*(∑ x∈P,f x) := by
  rw [sliceMean_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [show (fun S=>indicator S x*f x) = (fun S=>f x*indicator S x) from funext fun S=>mul_comm _ _,
    sliceMean_smul,one_label P r x hx hr,mul_comm]

theorem weighted_sample_support (P S : Finset V) (hS : S⊆P) (f : V→ℝ) :
    (∑ x∈S,f x)=(∑ x∈P,indicator S x*f x) := by
  have he : P.filter (fun x=>x∈S)=S := by ext x; exact mem_filter.trans (and_iff_right_of_imp (fun hx=>hS hx))
  simp only [indicator,ite_mul,one_mul,zero_mul,←sum_filter,he]

theorem actual_selected_empirical_tail [Fintype V]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (f : V→ℝ) (h0 : ∀ x,0≤f x)
    (t b : ℝ) (ht : 0≤t) (hb : 0<b) (K : ℕ) :
    probability (retainedSliceLaw P r hr)
       (fun S=>S⊆P ∧ ∃ D⊆S,D.card≤K ∧ t*(K:ℝ)+b < ∑ x∈D,f x) ≤
       (((r:ℝ)/P.card)*(∑ x∈P,topTail f t x))/b := by
  let F : Finset V → ℝ := fun S=>∑ x∈P,indicator S x*topTail f t x
  have hf (S : Finset V) : 0≤F S := sum_nonneg fun x _=>mul_nonneg
    (by unfold indicator; split <;> positivity)
    (by unfold topTail; split; exact h0 _; exact le_rfl)
  rw [← weighted_sample_expectation P r hr (topTail f t),←pathMean_sliceLaw P r hr]
  apply finite_predictable_markov _ _ F b hb hf
  rintro S ⟨hS,D,hD,hC,hE⟩
  have hh := tail_subset_splitting f h0 t ht S D hD K hC
  have he : (∑ x∈S,topTail f t x) = F S := weighted_sample_support P S hS (topTail f t)
  linarith

#print axioms actual_selected_empirical_tail
end
end JSP960.CriticalQuery.FixedSample
