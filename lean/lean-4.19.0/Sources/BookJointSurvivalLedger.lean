module

public import CodegreeMomentAssembly
@[expose] public section

/-!
# Relative normalization of a stopped two-book defect ledger

This module combines a zero-extra branch, finitely many completed branches,
and two stopped branches. They are annealed probabilities on one outcome law;
branch bounds are hypotheses, not assertions proved about the real process.
-/

namespace JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly
open scoped BigOperators

theorem prob_mono_on {W : Type*} (D : OutcomeLaw W) (P Q : W → Bool)
    (h : ∀ w ∈ D.outcomes, P w = true → Q w = true) :
    prob D P ≤ prob D Q := by
  unfold prob
  refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg w hw)
  cases hP : P w
  · cases Q w <;> simp [bit]
  · simp [bit, h w hw hP]

theorem prob_cover {W I : Type*} (D : OutcomeLaw W) (s : Finset I)
    (P : W → Bool) (Q : I → W → Bool)
    (h : ∀ w ∈ D.outcomes, P w = true → ∃ i ∈ s, Q i w = true) :
    prob D P ≤ ∑ i ∈ s, prob D (Q i) := by
  unfold prob
  simp only [Finset.sum_comm (s := s), ← Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg w hw)
  cases hP : P w
  · simp only [bit, ite_false, Bool.false_eq_true]
    exact Finset.sum_nonneg (fun i _ => by cases Q i w <;> simp)
  · obtain ⟨i,hi,hQ⟩ := h w hw hP
    simpa [bit,hQ] using
      (Finset.single_le_sum (f := fun i => bit (Q i w))
        (fun j _ => by cases hq : Q j w <;> simp [bit]) hi)

/-- Removing at most `c*j` root charges costs at most `L^(c*j)`.
    This also covers the overshoot branch, where all `r` charges are lost:
    put `j = r+1`, `c ≥ 1`, so the remaining exponent is exactly zero. -/
theorem root_charge_loss {q L δ : ℝ} (hq : 0 ≤ q) (hL : 1 ≤ L)
    (hqL : 1 ≤ q*L) (hδ : 0 ≤ δ) (r c j : ℕ) :
    (q*(1+δ))^(r-c*j) ≤ q^r * (1+δ)^r * (L^c)^j := by
  have hpow : 1 ≤ (q*L)^(min r (c*j)) := one_le_pow₀ hqL
  have hsum : r-c*j + min r (c*j) = r := by omega
  have hq0 : 0 ≤ q^(r-c*j) := pow_nonneg hq _
  have hM : L^(min r (c*j)) ≤ L^(c*j) := pow_le_pow_right₀ hL (min_le_right ..)
  have hA : (1+δ)^(r-c*j) ≤ (1+δ)^r :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le ..)
  calc
    _ = q^(r-c*j)*(1+δ)^(r-c*j) := mul_pow ..
    _ ≤ q^(r-c*j)*(1+δ)^r := mul_le_mul_of_nonneg_left hA hq0
    _ ≤ (q^(r-c*j)* (q*L)^(min r (c*j))) * (1+δ)^r :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hq0 hpow) (by positivity)
    _ = q^r * (1+δ)^r * L^(min r (c*j)) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, hsum]; ring
    _ ≤ q^r * (1+δ)^r * (L^c)^j := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- A complete branch bound with the *actual* integer number of unpaid roots.
    `B` is the per-extra cost before these roots are paid for. -/
theorem completed_branch_normalized {p q L B δ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hL : 1 ≤ L) (hqL : 1 ≤ q*L) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (r c j : ℕ) :
    p^(r+j)*B^j*(q*(1+δ))^(r-c*j) ≤
      (p*q)^r*(1+δ)^r*(p*B*L^c)^j := by
  calc
    _ ≤ p^(r+j)*B^j*(q^r*(1+δ)^r*(L^c)^j) :=
      mul_le_mul_of_nonneg_left (root_charge_loss hq hL hqL hδ r c j) (by positivity)
    _ = _ := by simp only [pow_add,mul_pow]; ring

theorem sum_extra_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (r : ℕ) :
    (∑ j ∈ Finset.range r, x^(j+1)) ≤ x/(1-x) := by
  have h : ∀ m : ℕ, (1-x)*(∑ j ∈ Finset.range m, x^(j+1)) = x - x^(m+1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ x (m+1)]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hx1)).2
  rw [mul_comm,h r]
  exact sub_le_self _ (pow_nonneg hx _)

structure StoppedLedger {W : Type*} (D : OutcomeLaw W) (P : W → Bool)
    (r c : ℕ) (p q L B ε₀ δ τ : ℝ) where
  zeroExtra : W → Bool
  withExtra : ℕ → W → Bool
  tooMany : W → Bool
  tooDeep : W → Bool
  cover : ∀ w ∈ D.outcomes, P w = true →
    zeroExtra w = true ∨ (∃ j < r, withExtra (j+1) w = true) ∨
    tooMany w = true ∨ tooDeep w = true
  zeroBound : prob D zeroExtra ≤ (1+ε₀)*p^r*(q*(1+δ))^r
  defectBound : ∀ j, 1 ≤ j → j ≤ r →
    prob D (withExtra j) ≤ p^(r+j)*B^j*(q*(1+δ))^(r-c*j)
  overshootBound : prob D tooMany ≤ p^(r+(r+1))*B^(r+1)
  rawBound : prob D tooDeep ≤ p^r*q^r*τ

/-- A single finite bound for all branches of the stopped ledger. Crucially
the raw-depth error carries the bare-seed prefix factor `p^r`. -/
theorem stopped_ledger_bound {W : Type*} (D : OutcomeLaw W) (P : W → Bool)
    {r c : ℕ} {p q L B ε₀ δ τ : ℝ}
    (ledger : StoppedLedger D P r c p q L B ε₀ δ τ)
    (hc : 1 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hL : 1 ≤ L) (hqL : 1 ≤ q*L)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hx : p*B*L^c < 1) :
    prob D P ≤ (p*q)^r * ((1+δ)^r * (1+ε₀ + (p*B*L^c)/(1-p*B*L^c)) + τ) := by
  let x := p*B*L^c
  let F : ℕ → W → Bool
    | 0 => ledger.zeroExtra
    | j+1 => if j = r then ledger.tooMany else if j = r+1 then ledger.tooDeep
             else ledger.withExtra (j+1)
  have hcover := prob_cover D (Finset.range (r+3)) P F ?_
  · have hStop : r-c*(r+1) = 0 := by
      apply Nat.sub_eq_zero_of_le
      calc
        r ≤ r+1 := Nat.le_succ _
        _ = 1*(r+1) := (one_mul _).symm
        _ ≤ c*(r+1) := Nat.mul_le_mul_right _ hc
    have hb := completed_branch_normalized hp hq hL hqL hB hδ r c (r+1)
    rw [hStop,pow_zero,mul_one] at hb
    rw [show r+3 = (r+1)+2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ'] at hcover
    have hF : (∑ j ∈ Finset.range r, prob D (F (j+1))) ≤
        (p*q)^r*(1+δ)^r * (∑ j ∈ Finset.range r, x^(j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simpa only [F,ite_eq_right (show j ≠ r by omega),ite_eq_right (show j ≠ r+1 by omega),x] using
        (ledger.defectBound (j+1) (by omega) (by omega)).trans
          (completed_branch_normalized hp hq hL hqL hB hδ r c (j+1))
    have hCover : prob D P ≤
        (∑ j ∈ Finset.range r, prob D (F (j+1))) +
          prob D ledger.zeroExtra + prob D ledger.tooMany + prob D ledger.tooDeep := by
      simpa [F,show r+1 ≠ r by omega] using hcover
    have hZero : prob D ledger.zeroExtra ≤ (p*q)^r*(1+δ)^r*(1+ε₀) := by
      convert ledger.zeroBound using 1
      rw [mul_pow,mul_pow]
      ring
    have hRaw : prob D ledger.tooDeep ≤ (p*q)^r*τ := by
      simpa only [mul_pow] using ledger.rawBound
    have hSum := sum_extra_le (show 0 ≤ x by dsimp [x]; positivity) hx (r+1)
    rw [Finset.sum_range_succ] at hSum
    calc
      _ ≤ ((p*q)^r*(1+δ)^r) *
          ((∑ j ∈ Finset.range r, x^(j+1))+(1+ε₀)+x^(r+1)) + (p*q)^r*τ := by
        rw [mul_add,mul_add]
        exact add_le_add (add_le_add (add_le_add hF hZero) (ledger.overshootBound.trans hb))
          hRaw |>.trans' hCover
      _ ≤ _ := by
        rw [show ((∑ j ∈ Finset.range r,x^(j+1))+(1+ε₀)+x^(r+1)) =
          (1+ε₀)+((∑ j ∈ Finset.range r,x^(j+1))+x^(r+1)) by ring, mul_assoc, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add_left
        exact mul_le_mul_of_nonneg_left (add_le_add_right hSum _) (by positivity)
  · intro w hw hP
    rcases ledger.cover w hw hP with h | ⟨j,hj,h⟩ | h | h
    · exact ⟨0,Finset.mem_range.mpr (by omega),h⟩
    · exact ⟨j+1,Finset.mem_range.mpr (by omega),by
        simpa [F,show j ≠ r by omega,show j ≠ r+1 by omega] using h⟩
    · exact ⟨r+1,Finset.mem_range.mpr (by omega), by simpa [F] using h⟩
    · exact ⟨r+2,Finset.mem_range.mpr (by omega), by
        simpa [show r+2 = (r+1)+1 by omega,F,show r+1 ≠ r by omega] using h⟩

end JSP960.BookJointSurvival

