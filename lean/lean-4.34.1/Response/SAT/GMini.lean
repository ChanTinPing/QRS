module

public import Response.SAT.GMiniData
public import Response.SATModel.CertifiedTable
public import Response.SATModel.Quotation
@[expose] public section

/-! Compression of the scalar geometric reference law to eleven atoms,
with its error certified directly in the spectral norm. -/

noncomputable section
namespace Response.SAT.Frame
open MeasureTheory Real Finset
open SATModel SATModel.Field SATModel.Field.Mesh SATModel.Pack
open scoped RealInnerProductSpace

def mini := law miniTable mini_pos

theorem mini_alive : Alive mini := law_alive _ _

def miniFraction (j : ℕ) := (miniCash j : ℝ) / 10^8

theorem read_mini (f : ℕ → ℝ) :
    ∑ i ∈ range 861,miniFraction i*f i =
      (pack miniTable).total (fun s => f s.1) / purse miniTable := by
  simp_rw [miniFraction,miniCash,div_mul_eq_mul_div,←sum_div]
  rw [samples_read miniTable mini_index,mini_mass,Nat.cast_pow,Nat.cast_ofNat]

theorem mini_total : ∑ i ∈ range 861, miniFraction i = 1 := by
  have h := read_mini (fun _ => 1)
  simp only [mul_one,Batch.constants] at h
  change ∑ i ∈ range 861,miniFraction i = (purse miniTable:ℝ) / purse miniTable at h
  rw [h,div_self (show (purse miniTable:ℝ) ≠ 0 by exact_mod_cast mini_pos.ne')]

theorem mini_vector : ∑ i ∈ range 861,miniFraction i • letter (position i) =
    SATModel.Field.spectrum mini := by
  have he (v : Space) :
      ⟪v,∑ i ∈ range 861,miniFraction i • letter (position i)⟫ =
      ⟪v,SATModel.Field.spectrum mini⟫ := by
    simp only [inner_sum,real_inner_smul_right]
    rw [read_mini (fun i => ⟪v,letter (position i)⟫),SATModel.Field.spectrum,inner_int mini_alive.letter,
      mini,law_eval]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜:=ℝ) |>.mp
  rw [inner_sub_right,he,sub_self]

theorem contrast_eq (i : ℕ) : realMass contrast i = sampleFraction i - miniFraction i := by
  simp only [realMass, contrast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat, sampleFraction, miniFraction, cash, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem contrast_variation : ∑ i ∈ range 861,|realMass contrast i| ≤ 2 := by
  refine le_trans (sum_le_sum (g := fun i => sampleFraction i + miniFraction i) ?_) ?_
  · intro i _
    rw [contrast_eq]
    have hp : 0 ≤ sampleFraction i := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hq : 0 ≤ miniFraction i := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp, abs_of_nonneg hq])
  · rw [sum_add_distrib, sample_total, mini_total]; norm_num

theorem contrast_vector :
    ∑ i ∈ range 861,realMass contrast i • letter (position i) =
      SATModel.Field.spectrum surrogate - SATModel.Field.spectrum mini := by
  rw [←small_vector, ←mini_vector, ←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [contrast_eq,sub_smul]

theorem mini_collapsed :
    (gramCost:ℝ)/quoteUnit = ∑ k ∈ range 73,tariff k * actualFee contrast k 861 := by
  rw [gramCost,sumZ_eq,Int.cast_sum,sum_div]
  apply sum_congr rfl
  intro k _
  rw [contrastFee,Int.cast_mul,quoteUnit,Nat.cast_mul,Nat.cast_pow,tariff,actualFee,
    div_mul_div_comm]

theorem mini_rounded (hs : ∑ i ∈ range 861, |realMass contrast i| ≤ 2) :
    |(gramCost:ℝ)/quoteUnit - bill (realMass contrast) 861 approxCharge| ≤
      20/10^42 := by
  have hw (i : ℕ) (hi : i < 861) : |realMass contrast i| ≤ 2 :=
    (single_le_sum (f:=fun k => |realMass contrast k|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hi)).trans hs
  rw [mini_collapsed,bill_split,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (div_le_div_of_nonneg_right tariff_size (by norm_num : (0:ℝ) ≤ 10^42))
  rw [sum_div]
  apply sum_le_sum
  intro k hk
  have hv := (accumulated_fee (Nat.le_of_lt_succ (mem_range.mp hk)) le_rfl hw).2
  rw [←mul_sub,abs_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hv.trans (by norm_num)) (abs_nonneg _)

theorem mini_price :
    (gramCost:ℝ) / quoteUnit ≤ 6352 / 10^14 := by
  have hu : (0:ℝ) < quoteUnit := by rw [unit_count]; norm_num
  rw [div_le_div_iff₀ hu (by norm_num)]
  exact_mod_cast gramCost_bound

/-- Certified directly by the signed Gram difference, not a coupling
between the two discrete laws. -/
theorem mini_near : ‖SATModel.Field.spectrum surrogate - SATModel.Field.spectrum mini‖ ≤
    0.000008 := by
  have hw := contrast_variation
  have he := (abs_sub_le _ (bill (realMass contrast) 861 approxCharge) _).trans
    (add_le_add (mini_rounded hw) (trunc_bill _ hw))
  rw [true_bill, contrast_vector] at he
  apply le_of_sq_le_sq _ (by norm_num)
  rw [←real_inner_self_eq_norm_sq]
  linarith only [(abs_le.mp he).1, mini_price]

end Response.SAT.Frame
