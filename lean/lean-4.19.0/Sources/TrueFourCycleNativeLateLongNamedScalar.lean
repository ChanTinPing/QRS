module

public import TrueFourCycleNativeLateLongNamedCatalogue
public import TrueFourCycleNativeLateLongExteriorFinalScalar
@[expose] public section

/-! The named marked dictionary has at most as many entries
as the already paid ordinary sheet at suffix length zero. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped BigOperators Topology
noncomputable section
set_option maxRecDepth 6000

def actualLongNamedLengthPrice (N p κ : ℝ) (a b : ℕ) : ℝ :=
  let np := a+1+b-557
  let α := paidWindowMass κ 1
  let seed : ℝ := 2*(a:ℝ)+4
  (N*(27^3*N)^b*(27^19*(2*(seed+(b:ℝ)+2))^41))*
    (p^(7+2*(a+b))*((Fintype.card (LongNamedPlans (a+1)×Fin (a+1)):ℝ)*
      (Real.exp 464*(464:ℝ)^(a+1+b)*(α^np/(np.factorial:ℝ)))))

theorem actual_named_length_price_le_zero_private
    {N p row κ : ℝ} (hN : 0≤N) (hp : 0≤p) (hκ : 1024≤κ) (a b : ℕ) :
    actualLongNamedLengthPrice N p κ a b≤actualLongExteriorLengthPrice N p row κ a b 0 := by
  unfold actualLongNamedLengthPrice actualLongExteriorLengthPrice
  rw [Fintype.card_prod (LongNamedPlans (a+1)) (Fin (a+1)),long_named_plans_card,Fintype.card_fin]
  simp only [Nat.add_zero,pow_zero,one_mul]
  push_cast
  have hα := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
  let x := 2*(2*(a:ℝ)+4+(b:ℝ)+2)
  have hx : 1≤x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]
  have hBound : ((a:ℝ)+1)≤42*(2*(a:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hF : (4*(6:ℝ)^20*23^(a+1))*((a:ℝ)+1)≤4*(6:ℝ)^20*(42*(2*(a:ℝ)+4))*23^(a+1) := by
    rw [show (4*(6:ℝ)^20*(42*(2*(a:ℝ)+4))*23^(a+1))=
       (4*(6:ℝ)^20*23^(a+1))*(42*(2*(a:ℝ)+4)) by ac_rfl]
    exact mul_le_mul_of_nonneg_left hBound (by positivity)
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (show (19:ℕ)≤20 by decide))
      (pow_le_pow_right₀ hx (show (41:ℕ)≤43 by decide)) (by positivity) (by norm_num)
  · have hh : (14624633760251904:ℝ)=4*6^20 := by norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)

theorem eventually_anchored_long_named_exterior_length_sum :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
    ∀ A B : ℕ,1024≤lowerCommonD n →
    (∑ a∈Finset.range A,∑ b∈Finset.range B,
      (n:ℝ)^a*actualLongNamedLengthPrice (n:ℝ) p (lowerCommonD n) a b)≤(n:ℝ)^(-9/4:ℝ) := by
  filter_upwards [eventually_anchored_long_actual_exterior_length_sum] with n h
  intro p hp hDen A B hκ
  have hMain := h p hp hDen A B 1 0 le_rfl (by linarith : (0:ℝ)≤3*lowerCommonD n) hκ
  simp only [Finset.sum_range_one] at hMain
  refine (Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>
    mul_le_mul_of_nonneg_left (actual_named_length_price_le_zero_private
      (row:=0) (Nat.cast_nonneg n) hp hκ a b) (by positivity)))).trans ?_
  have hNon : 0≤(∑ a∈Finset.range A,∑ b∈Finset.range B,
      (n:ℝ)^a*actualLongExteriorLengthPrice (n:ℝ) p 0 (lowerCommonD n) a b 0) := by
    have hα := (paid_window_small_on_unit hκ (by norm_num : (1:ℝ)∈Set.Icc 0 1)).1
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    unfold actualLongExteriorLengthPrice
    dsimp only
    rw [pow_zero]
    positivity
  linarith

end
end JSP960.TrueFourCycle
