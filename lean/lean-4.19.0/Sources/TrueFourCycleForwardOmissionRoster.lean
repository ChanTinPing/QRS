module

public import TrueFourCycleForwardCleanUnionMass
public import TrueFourCycleForwardPartialPayment
@[expose] public section

/-! Budget all choices of a bounded omitted set without opening any
extra ancestor clocks. The omission alphabet is polynomial in word
length and may be pulled out at the actual raw path cap. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.WitnessMass
open MeasureTheory Set
open scoped BigOperators
noncomputable section

def forwardOmissionChoices (n b : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.range (b+1)).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k)

theorem mem_forwardOmissionChoices (n b : ℕ) (s : Finset (Fin n)) :
    s∈forwardOmissionChoices n b ↔ s.card≤b := by
  classical
  constructor
  · intro hs
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hs
    rw [(Finset.mem_powersetCard.mp he).2]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  · intro hs
    exact Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩

theorem forwardOmissionChoices_card (n b : ℕ) :
    (forwardOmissionChoices n b).card≤(b+1)*(n+1)^b := by
  classical
  calc
    _ ≤ ∑ k∈Finset.range (b+1),((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Finset.card_biUnion_le
    _ = ∑ k∈Finset.range (b+1),n.choose k := by simp [Finset.card_powersetCard]
    _ ≤ ∑ _∈Finset.range (b+1),(n+1)^b := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.choose_le_pow n k).trans
        ((pow_le_pow_left' (Nat.le_succ n) k).trans
          (pow_le_pow_right₀ (by omega : 1≤n+1) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))
    _ = _ := by simp

theorem forward_paid_sum_with_bounded_omissions
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (offers : Finset Offer) (pivot : Offer)
    (B cap b : ℕ) (hRows : ∀ e,(incidence offers e).card≤B)
    (C s : ℝ) (hC : 1≤C) (hs : 0≤s)
    (cert : (n : ℕ)→List (ForwardArm×Offer)→Finset (Fin n)→Set X)
    (hPay : ∀ n≤cap,∀ w∈forwardWordChoices offers n (pivot,pivot),
      ∀ J∈forwardOmissionChoices n b,(ν (cert n w J)).toReal≤C^J.card*s^n/(n.factorial:ℝ)) :
    (∑ n∈Finset.range (cap+1),∑ w∈forwardWordChoices offers n (pivot,pivot),
      ∑ J∈forwardOmissionChoices n b,(ν (cert n w J)).toReal) ≤
      ((b+1:ℕ):ℝ)*((cap+1:ℕ):ℝ)^b*C^b*Real.exp (9*(B:ℝ)*s) := by
  classical
  let W n := forwardWordChoices offers n (pivot,pivot)
  let K := ((b+1:ℕ):ℝ)*((cap+1:ℕ):ℝ)^b*C^b
  have hK : 0≤K := by dsimp [K]; positivity
  have hOne (n : ℕ) (hn : n≤cap) (w : List (ForwardArm×Offer)) (hw : w∈W n) :
      ∑ J∈forwardOmissionChoices n b,(ν (cert n w J)).toReal≤K*(s^n/(n.factorial:ℝ)) := by
    calc
      _ ≤ ∑ _∈forwardOmissionChoices n b,C^b*(s^n/(n.factorial:ℝ)) := by
        apply Finset.sum_le_sum
        intro J hJ
        apply (hPay n hn w hw J hJ).trans
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC
          ((mem_forwardOmissionChoices _ _ _).mp hJ)) (by positivity)
      _ = ((forwardOmissionChoices n b).card:ℝ)*(C^b*(s^n/(n.factorial:ℝ))) := by simp
      _ ≤ K*(s^n/(n.factorial:ℝ)) := by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold K
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (forwardOmissionChoices_card n b).trans
          (Nat.mul_le_mul_left _ (pow_le_pow_left' (Nat.add_le_add_right hn 1) b))
  have hRowsum (n : ℕ) (hn : n∈Finset.range (cap+1)) :
      ∑ w∈W n,∑ J∈forwardOmissionChoices n b,(ν (cert n w J)).toReal ≤
        K*((9*(B:ℝ)*s)^n/(n.factorial:ℝ)) := by
    calc
      _ ≤ ∑ _∈W n,K*(s^n/(n.factorial:ℝ)) :=
        Finset.sum_le_sum (fun w hw => hOne n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) w hw)
      _ = K*(((W n).card:ℝ)*(s^n/(n.factorial:ℝ))) := by simp [mul_left_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [mul_pow,←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast forwardWordChoices_card offers B hRows n (pivot,pivot)
  calc
    _ ≤ ∑ n∈Finset.range (cap+1),K*((9*(B:ℝ)*s)^n/(n.factorial:ℝ)) :=
      Finset.sum_le_sum hRowsum
    _ = K*(∑ n∈Finset.range (cap+1),(9*(B:ℝ)*s)^n/(n.factorial:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) hK

end
end JSP960.TrueFourCycle
