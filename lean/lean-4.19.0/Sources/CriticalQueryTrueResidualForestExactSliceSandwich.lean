module

public import CriticalQueryTrueResidualForestExactSliceMonotone
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_bitfield_exact_slice_sandwich (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (f : Finset X→ℝ) (hAnti : ∀ A B,A⊆B→f B≤f A)
    (hf0 : ∀ A,0≤f A) (hf1 : ∀ A,f A≤1) (k : ℕ) (hk : k≤Fintype.card X) :
    let N := Fintype.card X
    let S := sliceMean (univ : Finset X) k f
    let F := pathMean (bitField q hp hq) (fun x=>f (forestPositiveSites x))
    F-(∑ i∈(range (N+1)).filter (fun i => i < k),forestBinomialMass N q i)≤S ∧
      S≤F+(∑ i∈(range (N+1)).filter (fun i => k < i),forestBinomialMass N q i) := by
  classical
  let N := Fintype.card X
  let U : Finset X := univ
  let m := fun i=>forestBinomialMass N q i
  let c := fun i=>sliceMean U i f
  let R := range (N+1)
  have hPos (i : ℕ) : 0≤m i := by unfold m forestBinomialMass; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hq) _)
  have hI (i : ℕ) (hi : i∈R) : i≤U.card := by
    rw [show U=(univ:Finset X) from rfl,card_univ]
    exact Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h0 (i : ℕ) : 0≤c i := by
    unfold c sliceMean
    exact div_nonneg (sum_nonneg (fun _ _=>hf0 _)) (Nat.cast_nonneg _)
  have h1 (i : ℕ) (hi : i≤U.card) : c i≤1 := by
    rw [←sliceMean_one U i hi]
    exact sliceMean_mono U i _ _ hf1
  have hT : (∑ i∈R,m i)=1 := by
    have h := forest_bitfield_mean_card_mixture (X:=X) q hp hq (fun _=>1)
    change pathMean (bitField q hp hq : FiniteLaw (X→Bool)) (fun _=>1)=
      ∑ i∈R,m i*sliceMean U i (fun _=>1) at h
    rw [pathMean] at h
    simp only [mul_one,(bitField q hp hq : FiniteLaw (X→Bool)).total] at h
    rw [h]
    exact sum_congr rfl (fun i hi=>by rw [sliceMean_one U i (hI i hi),mul_one])
  rw [forest_bitfield_mean_card_mixture q hp hq]
  change (∑ i∈R,m i*c i)-(∑ i∈R.filter (fun i => i < k),m i)≤c k ∧
    c k≤(∑ i∈R,m i*c i)+(∑ i∈R.filter (fun i => k < i),m i)
  have hK : k≤U.card := by simpa [U] using hk
  have he : c k=∑ i∈R,m i*c k := by rw [←sum_mul,hT,one_mul]
  constructor
  · rw [sub_le_iff_le_add,he,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h : i < k
    · rw [ite_eq_left h]
      have H := mul_le_mul_of_nonneg_left ((h1 i (hI i hi)).trans (le_add_of_nonneg_left (h0 k))) (hPos i)
      simpa only [mul_add,mul_one,add_comm] using H
    · rw [ite_eq_right h,add_zero]
      exact mul_le_mul_of_nonneg_left
        (forest_slice_antitone_cardinality U f hAnti k i (le_of_not_gt h) (hI i hi)) (hPos i)
  · rw [he,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h : k < i
    · rw [ite_eq_left h]
      have H := mul_le_mul_of_nonneg_left ((h1 k hK).trans (le_add_of_nonneg_left (h0 i))) (hPos i)
      simpa only [mul_add,mul_one,add_comm] using H
    · rw [ite_eq_right h,add_zero]
      exact mul_le_mul_of_nonneg_left
        (forest_slice_antitone_cardinality U f hAnti i k (le_of_not_gt h) hK) (hPos i)

#print axioms forest_bitfield_exact_slice_sandwich
end
end JSP960.CriticalQuery.FixedSample
