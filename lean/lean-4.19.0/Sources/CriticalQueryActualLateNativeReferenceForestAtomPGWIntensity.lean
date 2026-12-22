module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWRatio
public import Mathlib.Algebra.Order.Field.GeomSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

private theorem reference_abs_pow_succ (a b B : ℝ)
    (ha : 0≤a) (hb : 0≤b) (haB : a≤B) (hbB : b≤B) (n : ℕ) :
    |a^(n+1)-b^(n+1)| ≤ (n+1:ℕ)*|a-b| *B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : a^(n+1+1)-b^(n+1+1)=(a-b)*a^(n+1)+b*(a^(n+1)-b^(n+1)) := by
      simp only [pow_succ, add_assoc]
      ring
    have hB : 0≤B := ha.trans haB
    calc
      _ ≤ |a-b| *a^(n+1)+b*|a^(n+1)-b^(n+1)| := by
        rw [hh]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg (pow_nonneg ha _)])
      _ ≤ |a-b| *B^(n+1)+B*((n+1:ℕ)*|a-b| *B^n) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haB _) (abs_nonneg _))
          (mul_le_mul hbB ih (abs_nonneg _) hB)
      _ = _ := by rw [pow_succ B]; push_cast; ring

theorem reference_cycle_intensity_diff (a b B : ℝ) (L : ℕ)
    (ha : 0≤a) (hb : 0≤b) (haB : a≤B) (hbB : b≤B) (hB : B<1) :
    |(∑ m∈range L,referenceCycleRate a (m+3))-
      (∑ m∈range L,referenceCycleRate b (m+3))| ≤ |a-b|/(2*(1-B)) := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hB0 := ha.trans haB
  have hGen : ∀ m : ℕ,|referenceCycleRate a (m+3)-referenceCycleRate b (m+3)|≤
      (|a-b|/2)*B^m := by
    intro m
    unfold referenceCycleRate
    rw [←sub_div,abs_div,abs_of_pos (show 0<(2:ℝ)*((m+3:ℕ)+1) by positivity)]
    have h := reference_abs_pow_succ a b B ha hb haB hbB (m+3)
    have had : (m+3+1:ℕ)=m+4 := by omega
    rw [had] at h
    apply (div_le_iff₀ (show 0<(2:ℝ)*((m+3:ℕ)+1) by positivity)).mpr
    have hPow : B^(m+3)≤B^m := by simpa [pow_add] using mul_le_mul_of_nonneg_left (pow_le_one₀ hB0 hB.le (n:=3)) (pow_nonneg hB0 m)
    exact h.trans (by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hPow
        (show 0≤((m:ℝ)+4)*|a-b| by positivity)])
  calc
    _ ≤ ∑ m∈range L,(|a-b|/2)*B^m := sum_le_sum (fun m _=>hGen m)
    _ = (|a-b|/2)*(∑ m∈range L,B^m) := by rw [mul_sum]
    _ ≤ _ := by
      have hsum : (∑ m∈range L,B^m)≤1/(1-B) := by
        apply (le_div_iff₀ (sub_pos.mpr hB)).mpr
        rw [geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hB0 _)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [show 1-B≠0 by linarith])

#print axioms reference_cycle_intensity_diff
end
end JSP960.CriticalQuery.FixedSample
