module

public import BookSingleSurvivalRealRankBridge
@[expose] public section

/-! # Finite completion from one or two marked tips to a growing book -/
namespace JSP960.BookSingleSurvival.MarkedAverage
open MeasureTheory Set
open WitnessMass AnnealedBudget OffPathEnvelope
open scoped BigOperators ENNReal
noncomputable section

def completeBooks {A : Type*} [DecidableEq A] (available marked : Finset A) (k : ℕ) :
    Finset (Finset A) :=
  (available.powersetCard k).filter (fun B => marked ⊆ B)

/-- The completed book count is deterministic on the handoff host.
A marked witness need not be resampled for each completion. -/
theorem completion_count {A : Type*} [DecidableEq A]
    (available marked : Finset A) (k : ℕ) :
    (completeBooks available marked k).card ≤
      (available.card).choose (k-marked.card) := by
  classical
  have hMap (s : Finset A) (hs : s ∈ completeBooks available marked k) :
      s \ marked ∈ available.powersetCard (k-marked.card) := by
    obtain ⟨hm,hsub⟩ := Finset.mem_filter.mp hs
    obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hm
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans ha,by
      rw [Finset.card_sdiff_of_subset hsub,hc]⟩
  have hInj : Set.InjOn (fun s : Finset A => s \ marked) ↑(completeBooks available marked k) := by
    intro a ha b hb heq
    have hA := (Finset.mem_filter.mp (show a ∈ completeBooks available marked k from ha)).2
    have hB := (Finset.mem_filter.mp (show b ∈ completeBooks available marked k from hb)).2
    calc
      a = (a \ marked) ∪ marked := (Finset.sdiff_union_of_subset hA).symm
      _ = (b \ marked) ∪ marked := congrArg (· ∪ marked) heq
      _ = b := Finset.sdiff_union_of_subset hB
  rw [← Finset.card_powersetCard]
  exact Finset.card_le_card_of_injOn (fun s : Finset A => s \ marked) hMap hInj

theorem choose_real_upper (N j : ℕ) : (N.choose j:ℝ) ≤ (N:ℝ)^j/(j.factorial:ℝ) := by
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  apply (le_div_iff₀ hf).mpr
  have h := Nat.descFactorial_le_pow N j
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at h
  exact_mod_cast h

theorem completion_count_real {A : Type*} [DecidableEq A]
    (available marked : Finset A) (k : ℕ) {D : ℝ}
    (hAvail : (available.card:ℝ) ≤ D) :
    ((completeBooks available marked k).card:ℝ) ≤
      D^(k-marked.card)/((k-marked.card).factorial:ℝ) := by
  exact (Nat.cast_le.mpr (completion_count available marked k)).trans
    ((choose_real_upper _ _).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hAvail _) (by positivity)))

/-- Relative clock probability of the long branch decays by the
factorial bound at the retained depth. No independence is invoked
between different paths in the marked family. -/
theorem long_depth_tail
    (B : ℕ) (D : ℝ) (hD : 0 < D) (K d : ℕ)
    (hB : (B:ℝ) ≤ (K:ℝ)*D) :
    ((scale D)^3/((3:ℝ)/4)^2) * coeff (4*(B:ℝ)*timeBudget D) d ≤
      ((scale D)^3/((3:ℝ)/4)^2) * (scale D)^(4*K) / (2:ℝ)^d := by
  have hT := timeBudget_nonneg hD
  have hScale := scale_pos hD.le
  let x := 4 * (B:ℝ) * timeBudget D
  have hx : 0 ≤ x := by unfold x; positivity
  have hE : Real.exp (2*x) ≤ (scale D)^(4*K) := by
    have he : 2*x ≤ ((4*K:ℕ):ℝ)*(2*D*timeBudget D) := by
      push_cast
      have h := mul_le_mul_of_nonneg_right hB hT
      dsimp [x]
      nlinarith only [h]
    exact (Real.exp_le_exp.mpr he).trans_eq
      (by simpa [scale] using time_budget_exp_pow D hD (4*K))
  have hh := long_path_series ({d} : Finset ℕ) d hx
  have he : ({d} : Finset ℕ).filter (fun j => d ≤ j) = {d} := by
    ext i; simp only [Finset.mem_filter,Finset.mem_singleton]; aesop
  have h₁ : coeff x d ≤ Real.exp (2*x)/(2:ℝ)^d := by
    simpa only [he,Finset.sum_singleton] using hh
  have h₂ := h₁.trans (div_le_div_of_nonneg_right hE (by positivity))
  have hc : 0 ≤ (scale D)^3/((3:ℝ)/4)^2 := by positivity
  simpa [x,mul_div_assoc] using mul_le_mul_of_nonneg_left h₂ hc

/-- Short and initial extra branches both retain one extra p after
unmarked tips are completed. This lemma is valid for any nonnegative
joint marked budget supplied by the verified prefix and scanner. -/
theorem completed_marked_loss
    (n p D a₁ a₂ S : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) (hD : 0 ≤ D)
    (hS : 0 ≤ S) (hD' : D = n*p^2) (k : ℕ) (hk : 2 ≤ k)
    (h1 : a₁ ≤ S * n^(1+2) * p^(2*1+1))
    (h2 : a₂ ≤ S * n^(2+2) * p^(2*2+1)) :
    a₁*(D^(k-1)/((k-1).factorial:ℝ)) + a₂*(D^(k-2)/((k-2).factorial:ℝ)) ≤
      (n^2*D^k/(k.factorial:ℝ)) * (2*p*S*(k:ℝ)^2) := by
  have hfac (i : ℕ) : 0 ≤ D^(k-i)/((k-i).factorial:ℝ) := by positivity
  have hh1 := (mul_le_mul_of_nonneg_right h1 (hfac 1)).trans
    (by simpa [mul_assoc,pow_add,pow_mul,mul_comm,mul_left_comm] using
      complete_marked_tips n p D S hn hp hD hS hD' k 1 (by omega))
  have hh2 := (mul_le_mul_of_nonneg_right h2 (hfac 2)).trans
    (by simpa [mul_assoc,pow_add,pow_mul,mul_comm,mul_left_comm] using
      complete_marked_tips n p D S hn hp hD hS hD' k 2 hk)
  let Z := (n^2*D^k/(k.factorial:ℝ)) * (p*S)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hK : (k:ℝ) ≤ (k:ℝ)^2 := by
    have h : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hP := mul_le_mul_of_nonneg_left hK hZ

  have hL : a₁*(D^(k-1)/((k-1).factorial:ℝ)) ≤ Z*(k:ℝ) := by
    convert hh1 using 1
    dsimp [Z]; ring
  have hR : a₂*(D^(k-2)/((k-2).factorial:ℝ)) ≤ Z*(k:ℝ)^2 := by
    convert hh2 using 1
    dsimp [Z]; ring
  exact (add_le_add (hL.trans hP) hR).trans_eq (by dsimp [Z]; ring)

/-- Exact reindexing of the full finite book/mark sum followed by
completion. The bounds need hold uniformly over completions, not
assert that their conditioned clock events coincide. -/
theorem sum_over_completed_marks {A : Type*} [DecidableEq A]
    (available : Finset A) (k : ℕ) (marks : Finset (Finset A))
    (pairLoss : Finset A → Finset A → ℝ) (markLoss : Finset A → ℝ)
    (hMark : ∀ M ∈ marks, 0 ≤ markLoss M)
    (hUniform : ∀ M ∈ marks, ∀ B ∈ completeBooks available M k, pairLoss M B ≤ markLoss M) :
    ∑ B ∈ available.powersetCard k, ∑ M ∈ marks.filter (fun M => M ⊆ B), pairLoss M B ≤
      ∑ M ∈ marks, ((available.card).choose (k-M.card):ℝ) * markLoss M := by
  classical
  have he :
    (∑ B ∈ available.powersetCard k, ∑ M ∈ marks.filter (fun M => M ⊆ B), pairLoss M B) =
      ∑ M ∈ marks, ∑ B ∈ completeBooks available M k, pairLoss M B := by
    simp only [completeBooks,Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro M hM
  calc
    _ ≤ ∑ _ ∈ completeBooks available M k, markLoss M :=
      Finset.sum_le_sum (fun B hB => hUniform M hM B hB)
    _ = ((completeBooks available M k).card:ℝ)*markLoss M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (completion_count available M k)) (hMark M hM)

end
end JSP960.BookSingleSurvival.MarkedAverage

