module

public import Response.SATModel.Stationary
@[expose] public section

/-!
# Square-root prices without a square-root prior

The comparison law is on *warnings*. Its coordinatewise square root is
used only as a sequence of real numbers, not assumed to be a moment law.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter Finset Upper
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {C T : Law}

def rad (C : Law) (n : ℕ) := √(coord (spectrum C) n)
def rootPrice (C : Law) := ∑' j : ℕ, rad C j ^ 3 / ((j:ℝ)+1)
def flatScore (d : ℝ) (C : Law) := ledger d C - 4*d/3 * rootPrice C
def rootGap (T C : Law) := edgePrice T + 2*rootPrice C - 3*⟪vector T,spectrum C⟫

theorem spectrum_mem (hc : Alive C) (n : ℕ) : coord (spectrum C) n ∈ Set.Icc (0:ℝ) 1 := by
  rw [spectrum_coord hc]
  constructor
  · exact integral_nonneg fun z => pow_nonneg (sub_nonneg.mpr z.property.2) _
  · have h := integral_mono (μ := C.toMeasure) (f := fun z => (1-z.val)^(n+1))
      (SAT.compact_int (by fun_prop)) (integrable_const (1:ℝ))
      (fun z => pow_le_one₀ (sub_nonneg.mpr z.property.2) (sub_le_self _ z.property.1))
    simpa using h

theorem rad_sq (hc : Alive C) (n : ℕ) : (rad C n)^2 = coord (spectrum C) n :=
  Real.sq_sqrt (spectrum_mem hc n).1

theorem spectrum_total (hc : Alive C) :
    Summable (coord (spectrum C)) ∧ (∑' n,coord (spectrum C) n) ≤ reciprocal C := by
  have hx (i : ℕ) : Integrable (fun s => (1-s.val)^(i+1)) C.toMeasure :=
    SAT.compact_int (by fun_prop)
  have hh (n : ℕ) : ∑ j ∈ range n,coord (spectrum C) j ≤ reciprocal C := by
    simp only [spectrum_coord hc]
    rw [← integral_finsetSum _ (fun j _ => hx j)]
    refine integral_mono_ae (integrable_finsetSum _ (fun j _ => hx j)) hc.2 ?_
    filter_upwards [hc.1] with z hz
    have h₁ : 0 ≤ 1-z.val := sub_nonneg.mpr z.property.2
    have h₂ : 1-z.val < 1 := sub_lt_self _ hz
    have hf := summable_geometric_of_lt_one h₁ h₂
    have hg := tsum_geometric_of_lt_one h₁ h₂
    rw [sub_sub_cancel] at hg
    refine le_trans ?_ ((hf.sum_le_tsum (range n) (fun j _ => pow_nonneg h₁ j)).trans (le_of_eq hg))
    exact sum_le_sum fun _ _ => pow_le_pow_of_le_one h₁ h₂.le (by omega)
  have hs := summable_of_sum_range_le (fun i => (spectrum_mem hc i).1) hh
  exact ⟨hs,hs.tsum_le_of_sum_range_le hh⟩

theorem root_sum (hc : Alive C) :
    HasSum (fun j : ℕ => rad C j ^ 3 / ((j:ℝ)+1)) (rootPrice C) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun i => ?_) ?_ (spectrum_total hc).1)
  · unfold rad
    positivity
  intro i
  have h₀ : 0 ≤ rad C i := Real.sqrt_nonneg _
  have h₁ : rad C i ≤ 1 := (Real.sqrt_le_one).mpr (spectrum_mem hc i).2
  exact (div_le_self (pow_nonneg h₀ _) (by simp)).trans
    ((pow_le_pow_of_le_one h₀ h₁ (show 2≤3 by decide)).trans_eq (rad_sq hc i))

theorem root_gap_sum (ht : SAT.Regular T) (hc : Alive C) :
    HasSum (fun n : ℕ => cubic (moment T (n+1)) (rad C n) / ((n:ℝ)+1)) (rootGap T C) := by
  refine (((edge_sum ht).add ((root_sum hc).mul_left 2)).sub
    ((coord_inner (vector T) (spectrum C)).mul_left 3)).congr_fun ?_
  intro n
  rw [vector_coord ht,← rad_sq hc, cubic]
  ring

theorem root_gap_nonneg (ht : SAT.Regular T) (hc : Alive C) : 0 ≤ rootGap T C :=
  (root_gap_sum ht hc).nonneg (fun n => div_nonneg (mul_nonneg (sq_nonneg _)
    (add_nonneg (moment_mem _ _).1 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))) (by positivity))

/-- An elementary price for the discrepancy, valid for every order.
The finite allowance does not require an evaluation at any such order. -/
theorem cubic_price {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) (n : ℕ) :
    cubic a b / ((n:ℝ)+1) ≤ 25000000 * ((a^2-b^2)^2 / ((n:ℝ)+1)) +
      0.0000000000000005 * (a+b^2) + (if n < 100000000 then 0.000000000000000000000125 else 0) := by
  have hd : cubic a b ≤ 20000000 * (a^2-b^2)^2 + (a-b)^2 / 20000000 := by
    unfold cubic
    have hh := sq_nonneg (20000000*(a^2-b^2)-(a-b))
    linarith only [hh,mul_nonneg ha.1 (sq_nonneg (a-b))]
  have hd' : (a-b)^2 ≤ 100000000000000 * (a^2-b^2)^2 + 0.0000000000000025 := by
    have he : (a-b)^2 ≤ |a^2-b^2| := by
      rcases le_total a b with h | h
      · linarith only [neg_le_abs (a^2-b^2),mul_nonneg ha.1 (sub_nonneg.mpr h)]
      · linarith only [le_abs_self (a^2-b^2),mul_nonneg hb (sub_nonneg.mpr h)]
    have hf := sq_nonneg (100000000000000 * |a^2-b^2| - 1/2)
    nlinarith only [he,hf,sq_abs (a^2-b^2)]
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ha' := ha.1
  split
  · field_simp
    linarith only [hd,hd',mul_nonneg (add_nonneg ha' (sq_nonneg b)) (add_nonneg hn zero_le_one),hn]
  · rename_i ht
    have hl : (100000000:ℝ) ≤ n := by exact_mod_cast Nat.le_of_not_gt ht
    have hu : (a-b)^2 ≤ a+b^2 := by nlinarith only [mul_nonneg ha' hb,mul_le_of_le_one_right ha' ha.2]
    field_simp
    linarith only [hd,hu,sq_nonneg (a^2-b^2),
      mul_le_mul_of_nonneg_right hl (add_nonneg ha' (sq_nonneg b)),add_nonneg ha' (sq_nonneg b)]


theorem range_fee (N : ℕ) (a : ℝ) :
    HasSum (fun i : ℕ => if i < N then a else 0) ((N:ℝ)*a) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range N)
    (f := fun i => if i < N then a else (0:ℝ))
    (fun i hi => ite_eq_right (by simpa using hi : ¬ i < N))
  have hc : (∑ i ∈ range N, if i < N then a else (0:ℝ)) = ∑ _i ∈ range N,a :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  simpa only [hc,sum_const,card_range,nsmul_eq_mul] using hs

theorem root_gap_small (ht : T ∈ Box) (hc : Alive C) (hu : reciprocal C ≤ 5)
    (he : ‖movement C (warning T)‖ ≤ 0.00000000005) :
    rootGap T C ≤ 0.0000000000001 := by
  have hs := moment_summable ht.2.1
  have h₁ := (hasSum_nat_add_iff' 1).2 hs.hasSum
  simp only [sum_range_one,moment_zero] at h₁
  have h₂ := (spectrum_total hc).1.hasSum
  have h₃ := coord_inner (movement C (warning T)) (movement C (warning T))
  rw [real_inner_self_eq_norm_sq] at h₃
  have h₄ := range_fee 100000000 0.000000000000000000000125
  have htotal := ((h₃.mul_left 25000000).add ((h₁.add h₂).mul_left 0.0000000000000005)).add h₄
  refine le_trans (hasSum_le (fun i => ?_) (root_gap_sum ht.2.1 hc) htotal) ?_
  · simp only [movement,coord_sub,warning_coord ht.2.1,vector_coord ht.2.1,← sq]
    have h := cubic_price (moment_mem T (i+1)) (show 0 ≤ rad C i from Real.sqrt_nonneg _) i
    rw [rad_sq hc] at h
    exact h
  · have h := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hm := hs.tsum_le_of_sum_range_le (power_budget.mpr ht.2)
    push_cast
    linarith only [h,hm,(spectrum_total hc).2,hu]

#print axioms root_gap_small

end Response.SATModel.Field
