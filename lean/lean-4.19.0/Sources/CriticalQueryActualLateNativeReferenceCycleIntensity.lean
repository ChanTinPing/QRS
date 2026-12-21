module

public import CriticalQueryActualLateNativeReferenceCycleSurvival
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference Topology
open scoped Classical
noncomputable section

def referenceCycleRate (c : ℝ) (m : ℕ) : ℝ := c^(m+1)/(2*((m:ℝ)+1))

theorem reference_cycle_rate_nonneg (c : ℝ) (hc : 0≤c) (m : ℕ) :
    0≤referenceCycleRate c m := by unfold referenceCycleRate; positivity

theorem reference_cycle_family_intensity_le (r m : ℕ) (hm : 3≤m+1) (q : ℝ) (hq : 0≤q) :
    (∑ A∈referenceCycleMaskFamily r m,q^A.card)≤referenceCycleRate ((r:ℝ)*q) m := by
  rw [sum_congr rfl (fun A hA=>congrArg (fun n : ℕ=>q^n) (reference_cycle_mask_family_mem_length hm A hA)),
    sum_const,nsmul_eq_mul]
  unfold referenceCycleRate
  rw [mul_pow]
  have hn := reference_cycle_mask_family_card_scale r m hm
  have hC : 2*((m:ℝ)+1)*((referenceCycleMaskFamily r m).card:ℝ)≤(r:ℝ)^(m+1) := by
    exact_mod_cast hn
  apply (le_div_iff₀ (show 0<2*((m:ℝ)+1) by positivity)).mpr
  calc
    _=(2*((m:ℝ)+1)*((referenceCycleMaskFamily r m).card:ℝ))*q^(m+1) := by ring
    _≤_ := mul_le_mul_of_nonneg_right hC (pow_nonneg hq _)

theorem reference_all_cycle_intensity_le (r : ℕ) (q : ℝ) (hq : 0≤q) :
    (∑ A∈referenceAllCycleMaskFamily r,q^A.card)≤
      ∑ m∈(range r).filter (fun m=>3≤m+1),referenceCycleRate ((r:ℝ)*q) m := by
  let L := (range r).filter (fun m=>3≤m+1)
  have hd : L.toSet.PairwiseDisjoint (referenceCycleMaskFamily r) := by
    intro m hm j hj hne
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have h3m := (mem_filter.mp hm).2
    have h3j := (mem_filter.mp hj).2
    exact hne (Nat.add_right_cancel ((reference_cycle_mask_family_mem_length h3m A hA).symm.trans
      (reference_cycle_mask_family_mem_length h3j A hB)))
  change (∑ A∈L.biUnion (referenceCycleMaskFamily r),q^A.card)≤_
  rw [Finset.sum_biUnion hd]
  exact sum_le_sum (fun m hm=>reference_cycle_family_intensity_le r m (mem_filter.mp hm).2 q hq)

theorem reference_cycle_intensity_log_upper (r : ℕ) (hr : 2≤r)
    (q : ℝ) (hq : 0≤q) (hSub : (r:ℝ)*q<1) :
    (∑ A∈referenceAllCycleMaskFamily r,q^A.card)≤
      -(Real.log (1-(r:ℝ)*q))/2-((r:ℝ)*q)/2-((r:ℝ)*q)^2/4 := by
  let c := (r:ℝ)*q
  have hc : 0≤c := by positivity
  let L := (range r).filter (fun m=>3≤m+1)
  let f := referenceCycleRate c
  have hL : ∑ m∈L,f m + f 0 + f 1 = ∑ m∈range r,f m := by
    have h : ∀ m : ℕ,m∈(insert 1 (insert 0 L))↔m∈range r := by
      intro m
      simp only [mem_insert,mem_filter,mem_range,L]
      omega
    have hSet : insert 1 (insert 0 L)=range r := Finset.ext h
    rw [←hSet,sum_insert (by simp [L]),sum_insert (by simp [L])]
    ring
  have hSum : HasSum f (-Real.log (1-c)/2) := by
    have hh := (Real.hasSum_pow_div_log_of_abs_lt_one (show |c|<1 by rwa [abs_of_nonneg hc])).mul_left (1/2:ℝ)
    convert hh using 1
    · funext m
      simp only [f,referenceCycleRate,Nat.cast_add,Nat.cast_one]
      field_simp
    · ring
  have hs : ∑ m∈range r,f m≤-Real.log (1-c)/2 :=
    (hSum.summable.sum_le_tsum (range r) (fun m _=>reference_cycle_rate_nonneg c hc m)).trans_eq hSum.tsum_eq
  have h0 : f 0=c/2 := by simp [f,referenceCycleRate]
  have h1 : f 1=c^2/4 := by norm_num [f,referenceCycleRate]
  have hh := reference_all_cycle_intensity_le r q hq
  change (∑ A∈referenceAllCycleMaskFamily r,q^A.card)≤∑ m∈L,f m at hh
  change (∑ A∈referenceAllCycleMaskFamily r,q^A.card)≤-Real.log (1-c)/2-c/2-c^2/4
  linarith only [hh,hL,h0,h1,hs]

theorem reference_cycle_intensity_linear_upper (r : ℕ) (q : ℝ) (hq : 0≤q)
    (hc : (r:ℝ)*q≤1) :
    (∑ A∈referenceAllCycleMaskFamily r,q^A.card)≤r := by
  let L := (range r).filter (fun m=>3≤m+1)
  refine (reference_all_cycle_intensity_le r q hq).trans ?_
  have h (m : ℕ) : referenceCycleRate ((r:ℝ)*q) m≤1 := by
    apply (div_le_iff₀ (show 0<2*((m:ℝ)+1) by positivity)).mpr
    have hh := pow_le_one₀ (show 0≤(r:ℝ)*q by positivity) hc (n:=m+1)
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
  calc
    _≤∑ m∈L,(1:ℝ) := sum_le_sum (fun m _=>h m)
    _=(L.card:ℝ) := by simp
    _≤r := by exact_mod_cast (show L.card≤r by
      have hL := card_le_card (filter_subset (fun m=>3≤m+1) (range r))
      simpa [L] using hL)

#print axioms reference_cycle_intensity_log_upper
end
end JSP960.CriticalQuery.FixedSample
