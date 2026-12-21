module

public import BookSingleSurvivalWitnessMass
public import BookSingleSurvivalOffPathTiming
@[expose] public section

/-!
# Quantitative aggregation for the stopped single-book lower bound

The prefix event supplies exactly the seed plus twice the number of
ordinary births, with one extra edge in the defective case. The inputs
below are finite, quantitative bounds for those two length bins. The
extra edge's power is retained after the unqueried tips are completed.
-/
namespace JSP960.BookSingleSurvival.AnnealedBudget
open WitnessMass
open scoped BigOperators
noncomputable section

theorem timeBudget_nonneg {D : ℝ} (hD : 0 < D) : 0 ≤ timeBudget D := by
  unfold timeBudget
  exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)

def bareSeedMass (n p : ℝ) (m : Nat) : ℝ :=
  n^(m+2) * p^(2*m)

def eta (n p D : ℝ) (m : Nat) (H C r : Nat) : ℝ :=
  bareSeedMass n p m * (1+2*D)^H * p * (1+2*D)^(3*(2^r)*C)

theorem anneal_length_bins (S T U W : Finset Nat)
    (n p D : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) (hD : 0 < D)
    (m H C K r depth : Nat)
    (short long : ℝ)
    (hLongTail : (1+2*D)^(2*K) / (2:ℝ)^depth ≤ p * (1+2*D)^(3*(2^r)*C))
    (hShort : short ≤ (bareSeedMass n p m * (1+2*D)^H) * p *
      (∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, (a+b+c+1:ℝ)^r *
        coeff ((C:ℝ)*(2*D*timeBudget D)) a *
        coeff ((C:ℝ)*(2*D*timeBudget D)) b *
        coeff ((C:ℝ)*(2*D*timeBudget D)) c))
    (hLong : long ≤ (bareSeedMass n p m * (1+2*D)^H) *
      (∑ j ∈ W.filter (fun j => depth ≤ j), coeff ((K:ℝ)*(2*D*timeBudget D)) j)) :
    short + long ≤ 2 * eta n p D m H C r := by
  let x := (C:ℝ)*(2*D*timeBudget D)
  let y := (K:ℝ)*(2*D*timeBudget D)
  have ht := timeBudget_nonneg hD
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hPre : 0 ≤ bareSeedMass n p m * (1+2*D)^H := by
    unfold bareSeedMass
    positivity
  have h1 : Real.exp (3*((2:ℝ)^r*x)) = (1+2*D)^(3*(2^r)*C) := by
    rw [← time_budget_exp_pow D hD (3*(2^r)*C)]
    push_cast
    unfold x
    ring
  have h2 : Real.exp (2*y) = (1+2*D)^(2*K) := by
    rw [← time_budget_exp_pow D hD (2*K)]
    push_cast
    unfold y
    ring
  have hTail : Real.exp (2*y)/(2:ℝ)^depth ≤ p * Real.exp (3*((2:ℝ)^r*x)) := by
    rwa [h1,h2]
  have h := short_plus_long_budget S T U W depth r x y p
    (bareSeedMass n p m * (1+2*D)^H) hx hy hp hPre hTail short long hShort hLong
  rw [h1] at h
  dsimp [eta]
  nlinarith only [h]

/-- One finite annealed witness bound can be used with every completion:
this keeps the rarity factor p and a polynomial in the number of tips,
rather than dividing by the tiny probability of the full prefix book. -/
theorem completed_length_bins (n p D total : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) (hD : 0 < D)
    (hd : D = n*p^2) (k m H C r : Nat) (hm : m ≤ k)
    (h : total ≤ 2 * eta n p D m H C r) :
    total * (D^(k-m)/((k-m).factorial:ℝ)) ≤
      (n^2*D^k/(k.factorial:ℝ)) *
        (p * (2 * (1+2*D)^(H+3*(2^r)*C)) * (k:ℝ)^m) := by
  have hfac : 0 ≤ D^(k-m)/((k-m).factorial:ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_right h hfac).trans
  have hn₀ : 0 ≤ (2 * (1+2*D)^(H+3*(2^r)*C)) := by positivity
  have hbase := complete_marked_tips n p D (2 * (1+2*D)^(H+3*(2^r)*C))
    hn hp hD.le hn₀ hd k m hm
  dsimp [eta,bareSeedMass]
  simp only [pow_add p (2*m) 1, pow_one,pow_add (1+2*D) H] at hbase
  convert hbase using 1 <;> ring

/-- Final averaging step with *finite* prefix weights: each parent
outcome has a favourable book population. The calibrated private
positive probability supplies the leading factor and pays the same
relative witness bound, with no independence across different books. -/
theorem rare_book_average {I J : Type*}
    (s : Finset I) (books : I → Finset J)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (real ideal bad : I → J → ℝ) (qLo qHi target pop loss : ℝ)
    (hqLo : 0 ≤ qLo) (hqHi : 0 ≤ qHi) (hTarget : 0 ≤ target)
    (hBad : ∀ i ∈ s, ∀ j ∈ books i, 0 ≤ bad i j)
    (hTruth : ∀ i ∈ s, ∀ j ∈ books i,
      real i j ≥ ideal i j * (1-bad i j))
    (hLow : ∀ i ∈ s, ∀ j ∈ books i, qLo * target ≤ ideal i j)
    (hHi : ∀ i ∈ s, ∀ j ∈ books i, ideal i j ≤ qHi * target)
    (hPop : pop ≤ ∑ i ∈ s, w i * ((books i).card:ℝ))
    (hLoss : (∑ i ∈ s, w i * ∑ j ∈ books i, bad i j) ≤ loss) :
    target * (qLo * pop - qHi * loss) ≤ ∑ i ∈ s, w i * ∑ j ∈ books i, real i j := by
  have hl : target * (qLo*pop - qHi*loss) ≤
      (qLo*target)*(∑ i ∈ s, w i*((books i).card:ℝ)) -
        (qHi*target)*(∑ i ∈ s, w i*∑ j ∈ books i, bad i j) := by
    have hL := mul_le_mul_of_nonneg_left hPop (mul_nonneg hqLo hTarget)
    have hR := mul_le_mul_of_nonneg_left hLoss (mul_nonneg hqHi hTarget)
    nlinarith only [hL,hR]
  apply hl.trans
  have he : (qLo*target)*(∑ i ∈ s, w i*((books i).card:ℝ)) -
      (qHi*target)*(∑ i ∈ s, w i*∑ j ∈ books i, bad i j) =
      ∑ i ∈ s, w i * ∑ j ∈ books i, (qLo*target - qHi*target*bad i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      ring
  rw [he]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply Finset.sum_le_sum
  intro j hj
  have hmult := mul_le_mul_of_nonneg_right (hHi i hi j hj) (hBad i hi j hj)
  nlinarith only [hLow i hi j hj,hTruth i hi j hj,hmult]

/-- Uniform loss when each witness marks either one or two actual
tips. More weakly specified side marks are not multiplied by the full
book rarity. -/
theorem two_marked_sizes_budget (n p D first second : ℝ)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hD : 0 < D) (hd : D = n*p^2)
    (k H C r : Nat) (hk : 2 ≤ k)
    (hOne : first ≤ 2 * eta n p D 1 H C r)
    (hTwo : second ≤ 2 * eta n p D 2 H C r) :
    first*(D^(k-1)/((k-1).factorial:ℝ)) + second*(D^(k-2)/((k-2).factorial:ℝ)) ≤
      (n^2*D^k/(k.factorial:ℝ)) *
        (p * (4*(1+2*D)^(H+3*(2^r)*C)) * (k:ℝ)^2) := by
  have h₁ := completed_length_bins n p D first hn hp hD hd k 1 H C r (by omega) hOne
  have h₂ := completed_length_bins n p D second hn hp hD hd k 2 H C r hk hTwo
  let A := (n^2*D^k/(k.factorial:ℝ))*p*(2*(1+2*D)^(H+3*(2^r)*C))
  have hA : 0 ≤ A := by unfold A; positivity
  have hkk : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hK : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have hh : A * (k:ℝ) ≤ A * (k:ℝ)^2 := mul_le_mul_of_nonneg_left hK hA
  dsimp [A] at hh
  norm_num only [pow_one] at h₁
  nlinarith only [h₁,h₂,hh]

end
end JSP960.BookSingleSurvival.AnnealedBudget
