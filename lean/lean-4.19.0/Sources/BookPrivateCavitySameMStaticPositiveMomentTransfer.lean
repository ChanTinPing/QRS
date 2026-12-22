module


public import BookPrivateCavitySameMStaticFiniteMoments
public import BookPrivateCavitySameMStaticMaskTransfer
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
variable {I Ω : Type*} [Fintype I] [Fintype Ω]

noncomputable def literalPositiveCount (ok : I→Ω→Bool) (x : Ω) : ℝ :=
  ∑ i, if ok i x then 1 else 0

theorem literalPositiveCount_expectation (P : Ω→ℝ) (ok : I→Ω→Bool) :
    finiteWeightedMean P (literalPositiveCount ok)=∑ i,weightedTest P (ok i) := by
  unfold literalPositiveCount
  rw [finiteWeightedMean_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold finiteWeightedMean weightedTest
  apply Finset.sum_congr rfl
  intro x _
  cases h : ok i x <;> simp [h]

theorem literalPositiveCount_second_moment (P : Ω→ℝ) (ok : I→Ω→Bool) :
    finiteWeightedMean P (fun x=>(literalPositiveCount ok x)^2)=
      ∑ i,∑ j,weightedTest P (fun x=>ok i x && ok j x) := by
  unfold literalPositiveCount
  rw [finiteWeightedMean_count_sq]
  congr 1
  funext i
  apply Finset.sum_congr rfl
  intro j _
  unfold finiteWeightedMean weightedTest
  apply Finset.sum_congr rfl
  intro x _
  cases hi : ok i x <;> cases hj : ok j x <;> simp [hi,hj]

set_option maxHeartbeats 400000 in
theorem literalPositiveCount_normalized_L2_bound
    (P : Ω→ℝ) (hMass : ∑ x,P x=1) (ok : I→Ω→Bool) (overlap : I→I→Bool)
    (N m ε q S : ℝ) (hN : 0<N) (hm : 0≤m) (hq : 0≤q)
    (hMarg : N*(m-ε)≤∑ i,weightedTest P (ok i))
    (hPair : ∀ i j, overlap i j=false → weightedTest P (fun x=>ok i x && ok j x)≤q)
    (hOverlap : (∑ i,∑ j,if overlap i j then weightedTest P (fun x=>ok i x && ok j x) else 0) ≤ S) :
    finiteWeightedMean P (fun x=>(literalPositiveCount ok x/N-m)^2)≤
      ((Fintype.card I:ℝ)^2*q+S)/N^2-m^2+2*m*ε := by
  rw [finiteWeightedMean_centered_sq P hMass]
  have hFirst : finiteWeightedMean P (fun x=>literalPositiveCount ok x/N) =
      (∑ i,weightedTest P (ok i))/N := by
    rw [←literalPositiveCount_expectation]
    unfold finiteWeightedMean
    simp only [Finset.sum_div,mul_div_assoc]
  have hSecond : finiteWeightedMean P (fun x=>(literalPositiveCount ok x/N)^2)=
      (∑ i,∑ j,weightedTest P (fun x=>ok i x && ok j x))/N^2 := by
    rw [←literalPositiveCount_second_moment]
    unfold finiteWeightedMean
    simp only [div_pow,Finset.sum_div,mul_div_assoc]
  rw [hFirst,hSecond]
  have hPair' : (∑ i,∑ j,weightedTest P (fun x=>ok i x && ok j x)) ≤
      (Fintype.card I:ℝ)^2*q+S := by
    calc
      _ ≤ ∑ i : I,∑ j : I,(q+(if overlap i j then weightedTest P (fun x=>ok i x && ok j x) else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        cases hO : overlap i j
        · simpa [hO] using hPair i j hO
        · simpa [hO] using (le_add_of_nonneg_left hq : weightedTest P (fun x=>ok i x && ok j x)≤q+_)
      _ = (Fintype.card I:ℝ)^2*q+
          ∑ i,∑ j,if overlap i j then weightedTest P (fun x=>ok i x && ok j x) else 0 := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
        ring
      _ ≤ _ := add_le_add_right hOverlap _
  have h1 : m-ε≤(∑ i,weightedTest P (ok i))/N := (le_div_iff₀ hN).mpr (by simpa [mul_comm] using hMarg)
  have h2 := div_le_div_of_nonneg_right hPair' (sq_nonneg N)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0≤2*m from mul_nonneg (by norm_num) hm)
  linarith

end JSP960.BookPrivateCavity.SameM

