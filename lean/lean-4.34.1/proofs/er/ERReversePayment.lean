module

public import ERReverseBranch
public import ERHistoryWords
@[expose] public section

/-! Compare two parent symbols with the same forward half. The
child-test discrepancy is charged under the original star, while
the distributional change is paid at the forward anchor. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} {J : Type} [Fintype J] (hk : 2 ≤ k) (ν : Probe.Law J) (U : J → ER.Law)
    (B : (Fin n → J) → J)

def bias (a : Tag J k) (x : UnitInterval) :=
  ν.w a.2.1 * (compatible a.1.2 a.2.2 * rate hk (U a.2.1) a.2.2 x)

theorem bias_nn (a : Tag J k) (x : UnitInterval) : 0 ≤ bias hk ν U a x :=
  mul_nonneg (ν.nonneg _) (mul_nonneg (by unfold compatible; split <;> norm_num)
    (rate_nonneg hk _ _ _))

def Anchored (a b : Tag J k) (c δ : ℝ) :=
  0 ≤ δ ∧ a.1 = b.1 ∧ ∀ x, |bias hk ν U a x - c * bias hk ν U b x| ≤
    δ * |x.val - wild (U a.1.1)|

def inputBill (a : J) (h : Fin n → J) (u : Inputs n) :=
  if B h = a then |(message hk u).val - wild (U a)| else 0

omit [Fintype J] in
theorem inputBill_cont (a : J) (h : Fin n → J) : Continuous (inputBill hk U B a h) := by
  unfold inputBill
  split
  · exact ((continuous_subtypeVal.comp (continuous_message hk n)).sub continuous_const).abs
  exact continuous_const

theorem cavity_compare (u : Inputs n) (x : Option (Fin k)) (f g W : Word k n → ℝ)
    (g₂ : ∀ w, |g w| ≤ 2) (le : ∀ w, f w - g w ≤ W w)
    {r s e : ℝ} (hr : 0 ≤ r) (err : |r - s| ≤ e) :
    r * cavityTest hk u x f - s * cavityTest hk u x g - r * cavityTest hk u x W ≤ 2*e := by
  have cmp : cavityTest hk u x f - cavityTest hk u x g ≤ cavityTest hk u x W := by
    unfold cavityTest
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro w _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le _) (cavity_nn hk _ _ _)
  have bd : |cavityTest hk u x g| ≤ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans
      (b:=∑ w, cavityMass hk u x w * 2) (sum_le_sum fun w _ => ?_) ?_)
    · rw [abs_mul,abs_of_nonneg (cavity_nn hk _ _ _)]
      exact mul_le_mul_of_nonneg_left (g₂ w) (cavity_nn hk _ _ _)
    rw [← sum_mul,cavity_sum]
    have h := (single_le_sum (f:=(theta hk (message hk u)).w)
      (fun _ _ => Probe.Law.nonneg _ _) (mem_univ x)).trans_eq (Probe.Law.total _)
    linarith
  have h := (le_abs_self ((r-s) * cavityTest hk u x g)).trans
    ((abs_mul _ _).le.trans (mul_le_mul err bd (abs_nonneg _) ((abs_nonneg _).trans err)))
  linarith only [h,mul_le_mul_of_nonneg_left cmp hr]

theorem star_compare (i : Fin (n+1)) {a b : Tag J k} {c δ : ℝ}
    (cost : Anchored hk ν U a b c δ) (f g W : PhysicalWord J k n → ℝ)
    (g₂ : ∀ w, |g w| ≤ 2)
    (step : ∀ h w, f (replaceParent B i a.2 h w) - g (replaceParent B i b.2 h w) ≤
      W (replaceParent B i a.2 h w)) :
    starRead hk ν U B i a f - c * starRead hk ν U B i b g ≤
      starRead hk ν U B i a W + 2 * δ * raw ν U (inputBill hk U B a.1.1) := by
  rw [← sub_le_iff_le_add',branch_read,branch_read,branch_read,← raw_scale,← raw_scale]
  have cf := branch_cont hk ν U B i a f
  have cg (h) : Continuous (fun u => c * branch hk ν U B i b g h u) :=
    continuous_const.mul (branch_cont hk ν U B i b g h)
  have cw := branch_cont hk ν U B i a W
  erw [raw_sub ν U cf cg,raw_sub ν U (fun h => (cf h).sub (cg h)) cw]
  refine raw_mono ν U (fun h => ((cf h).sub (cg h)).sub (cw h))
    (fun h => continuous_const.mul (inputBill_cont hk U B a.1.1 h)) ?_
  intro h u
  have he := cost.2.1
  by_cases hx : B h = a.1.1
  · have cmp := cavity_compare hk u a.1.2 (fun w => f (replaceParent B i a.2 h w))
      (fun w => g (replaceParent B i b.2 h w)) (fun w => W (replaceParent B i a.2 h w))
      (fun _ => g₂ _) (step h) (bias_nn hk ν U a _) (cost.2.2 (message hk u))
    simp only [bias,← he] at cmp
    simp only [Pi.sub_apply,branch,inputBill,← he,hx,↓reduceIte]
    linarith only [cmp]
  simp [branch,inputBill,← he,hx]

#print axioms star_compare
end Response.ERLower.WordKernel
