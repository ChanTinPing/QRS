module

public import Response.SATModel.Accumulation
public import Response.SATModel.CashBridge
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology


def sampleFraction (i : ℕ) := (sampleCash i:ℝ) / 10^18

theorem samples_read (l : Table) (hl : ∀ p ∈ l,p.1 < 861) (f : ℕ → ℝ) :
    (∑ i ∈ range 861,((pack l).read (fun p => if p.1=i then 1 else 0):ℝ) * f i)
      = (pack l).total (fun s => f s.1) := by
  induction l with
  | nil => simp [pack,Batch.rows,Batch.sumReal,Batch.sumNat]
  | cons s t ih =>
    have hs : s.1 ∈ range 861 := mem_range.mpr (hl s (by simp))
    have he (i : ℕ) : (pack (s::t)).read (fun p => if p.1=i then 1 else 0) =
        (if s.1=i then s.2 else 0)+(pack t).read (fun p => if p.1=i then 1 else 0) := by
      simp [pack,Batch.rows,Batch.sumNat,mul_ite]
    simp_rw [he,Nat.cast_add,add_mul]
    rw [sum_add_distrib,ih (fun p hp => hl p (by simp [hp]))]
    have hu : (∑ i ∈ range 861,(↑(if s.1=i then s.2 else 0:ℕ):ℝ)*f i) = s.2*f s.1 := by
      rw [sum_eq_single_of_mem s.1 hs]
      · simp
      intro i _ hi
      simp [Ne.symm hi]
    rw [hu];rfl

theorem read_small (f : ℕ → ℝ) :
    ∑ i ∈ range 861,sampleFraction i*f i =
      (pack small).total (fun s => f s.1) / purse small := by
  have hs : ∀ p ∈ small,p.1 < 861 := by decide +kernel
  simp_rw [sampleFraction,sampleCash,div_mul_eq_mul_div,←sum_div]
  rw [samples_read small hs,small_mass,Nat.cast_pow,Nat.cast_ofNat]

theorem sample_total : ∑ i ∈ range 861,sampleFraction i = 1 := by
  have h := read_small (fun _ => 1)
  simp only [mul_one,Batch.constants] at h
  change ∑ i ∈ range 861,sampleFraction i = (purse small:ℝ) / purse small at h
  rw [h,div_self (show (purse small:ℝ) ≠ 0 by exact_mod_cast small_pos.ne')]

theorem small_vector : ∑ i ∈ range 861,sampleFraction i • letter (position i) =
    spectrum surrogate := by
  have he (v : Space) :
      ⟪v,∑ i ∈ range 861,sampleFraction i • letter (position i)⟫ =
      ⟪v,spectrum surrogate⟫ := by
    simp only [inner_sum,real_inner_smul_right]
    rw [read_small (fun i => ⟪v,letter (position i)⟫),spectrum,inner_int surrogate_alive.letter,
      surrogate,law_eval]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
  rw [inner_sub_right,he,sub_self]

theorem booked_value {i : ℕ} (hi : i < 861) (b : Bool) :
    realMass (balance b) i = pay i - (if b then sampleFraction i else 0) := by
  have hh : 860-i < 861 := by omega
  rw [realMass,balance,digit_history,ite_eq_left hh,
    show 861-1-(860-i) = i by omega,Int.cast_sub,Int.cast_natCast,sub_div,pay]
  cases b
  · simp
  · simp only [ite_true,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
      sampleFraction,cash,Nat.cast_pow,Nat.cast_ofNat];ring

theorem variation_ok (b : Bool) : ∑ i ∈ range 861,|realMass (balance b) i| ≤ 2 := by
  have hs : (∑ i ∈ range 861,(pay i+sampleFraction i)) ≤ 2 := by
    rw [sum_add_distrib,sample_total]
    linarith only [paid_balance.2]
  apply le_trans _ hs
  apply sum_le_sum
  intro i hi
  have hp := pay_nonneg i
  have hq : 0 ≤ sampleFraction i := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  rw [booked_value (mem_range.mp hi)]
  cases b
  · rw [ite_eq_right (by decide), sub_zero, abs_of_nonneg hp]
    exact le_add_of_nonneg_right hq
  · exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp,ite_eq_left rfl,abs_of_nonneg hq])

theorem value_vector (b : Bool) :
    ∑ i ∈ range 861,realMass (balance b) i • letter (position i) =
      lowerArm - (if b then spectrum surrogate else 0) := by
  rw [←small_vector,lowerArm]
  cases b
  · rw [ite_eq_right (by decide),sub_zero]
    exact sum_congr rfl (fun i hi => by rw [booked_value (mem_range.mp hi)];simp)
  · rw [ite_eq_left rfl,←sum_sub_distrib]
    exact sum_congr rfl (fun i hi => by rw [booked_value (mem_range.mp hi),sub_smul];rfl)

#print axioms variation_ok
#print axioms value_vector
end Response.SATModel.Field.Mesh
