module

public import CriticalQueryTrueResidualForestBinomialSandwichTail
public import CriticalQueryTrueResidualForestPlantedCoreAbsence
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestSliceNoCore (S : Finset (Finset V)) (T : Finset V) : ℝ :=
  if ∀ F∈S,¬F⊆T then 1 else 0

theorem forest_slice_core_absence_from_iid_bounds (S : Finset (Finset V)) (k : ℕ)
    (hk : k≤Fintype.card V) (qLo qHi tLo tHi lo hi : ℝ)
    (hLo : 0≤qLo) (hLo₁ : qLo≤1) (hHi : 0≤qHi) (hHi₁ : qHi≤1)
    (htLo : 0≤tLo) (htLo₁ : tLo≤1) (htHi : 0≤tHi) (htHi₁ : tHi≤1)
    (hlo : lo≤eventProb (bitField qHi hHi hHi₁) (avoids (fun F=>allPresent F) S))
    (hhi : eventProb (bitField qLo hLo hLo₁) (avoids (fun F=>allPresent F) S)≤hi) :
    let N := Fintype.card V
    let P := sliceMean (univ:Finset V) k (forestSliceNoCore S)
    let eLo := Real.exp ((N:ℝ)*qLo*tLo^2-tLo*((k:ℝ)-(N:ℝ)*qLo))
    let eHi := Real.exp ((N:ℝ)*qHi*tHi^2-tHi*((N:ℝ)*qHi-(k:ℝ)))
    lo-eHi≤P ∧ P≤hi+eLo := by
  let f := forestSliceNoCore S
  have hF (A B : Finset V) (hAB : A⊆B) : f B≤f A := by
    unfold f forestSliceNoCore
    by_cases H : ∀ F∈S,¬F⊆B
    · rw [ite_eq_left H,ite_eq_left (fun F hF hFA=>H F hF (hFA.trans hAB))]
    · rw [ite_eq_right H]
      split <;> norm_num
  have hf0 (A : Finset V) : 0≤f A := by unfold f forestSliceNoCore; split <;> norm_num
  have hf1 (A : Finset V) : f A≤1 := by unfold f forestSliceNoCore; split <;> norm_num
  have hMean (q : ℝ) (h0 : 0≤q) (h1 : q≤1) :
      pathMean (bitField q h0 h1) (fun x=>f (forestPositiveSites x))=
        eventProb (bitField q h0 h1) (avoids (fun F=>allPresent F) S) := by
    unfold pathMean eventProb
    apply sum_congr rfl
    intro x hx
    unfold avoids allPresent f forestSliceNoCore forestPositiveSites
    simp only [subset_iff,mem_filter,mem_univ,true_and,mul_ite,mul_one,mul_zero]
    have he : (∀ F∈S,¬∀ ⦃z : V⦄,z∈F→x z=true)↔(∀ F∈S,¬∀ z∈F,x z=true) := by
      constructor
      · intro h F hF hZ
        exact h F hF (fun z hz=>hZ z hz)
      · intro h F hF hZ
        exact h F hF (fun z hz=>hZ hz)
    by_cases h : ∀ F∈S,¬∀ z∈F,x z=true
    · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun H=>h (he.mp H)),ite_eq_right h]
  have hLower := (forest_bitfield_exact_slice_sandwich qHi hHi hHi₁ f hF hf0 hf1 k hk).1
  have hUpper := (forest_bitfield_exact_slice_sandwich qLo hLo hLo₁ f hF hf0 hf1 k hk).2
  dsimp only at hLower hUpper ⊢
  rw [hMean] at hLower hUpper
  have hp := (forest_binomial_two_one_sided_tails (Fintype.card V) k qHi tHi hHi hHi₁ htHi htHi₁).2
  have hm := (forest_binomial_two_one_sided_tails (Fintype.card V) k qLo tLo hLo hLo₁ htLo htLo₁).1
  have hbp (j : ℕ) : 0≤forestBinomialMass (Fintype.card V) qHi j := by
    unfold forestBinomialMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hHi _)) (pow_nonneg (sub_nonneg.mpr hHi₁) _)
  have hbm (j : ℕ) : 0≤forestBinomialMass (Fintype.card V) qLo j := by
    unfold forestBinomialMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hLo _)) (pow_nonneg (sub_nonneg.mpr hLo₁) _)
  have hsP : (range (Fintype.card V+1)).filter (fun j=>j<k)⊆(range (Fintype.card V+1)).filter (fun j=>j≤k) := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.le⟩
  have hsM : (range (Fintype.card V+1)).filter (fun j=>k<j)⊆(range (Fintype.card V+1)).filter (fun j=>k≤j) := by
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.le⟩
  have hLp := (sum_le_sum_of_subset_of_nonneg hsP (fun j _ _=>hbp j)).trans hp
  have hLm := (sum_le_sum_of_subset_of_nonneg hsM (fun j _ _=>hbm j)).trans hm
  exact ⟨(sub_le_sub hlo hLp).trans hLower,hUpper.trans (add_le_add hhi hLm)⟩

#print axioms forest_slice_core_absence_from_iid_bounds
end
end JSP960.CriticalQuery.FixedSample
