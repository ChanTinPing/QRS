module

public import CriticalQueryActualHistoryChernoff
@[expose] public section

/-!
# Coarse true exposure caps are sufficient for the signed FIFO estimate
The sharper r^(-1/3) cancellation needed to calibrate the global queue drift
is not needed for the small-width bin concentration. We only need the
ordinary finite-population rate and the number of already known statuses.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable section

theorem traceCursor_shrinks (U : Finset V) (k : ℕ) (zs : List (Observation V)) :
    (traceCursor U k zs).1 ⊆ U ∧ (traceCursor U k zs).2 ≤ k := by
  induction zs generalizing U k with
  | nil => simp [traceCursor]
  | cons z zs ih =>
    cases z with
    | batch B H =>
      simp only [traceCursor]
      have h := ih (U\B) (k-H.card)
      exact ⟨h.1.trans sdiff_subset, h.2.trans (Nat.sub_le _ _)⟩
    | restart x =>
      simp only [traceCursor]
      have h := ih (U.erase x) (k-1)
      exact ⟨h.1.trans (erase_subset _ _), h.2.trans (Nat.sub_le _ _)⟩

/-- Identity and quantitative bias if the number of exposed labels is at
most half the host. Exposed retained statuses and exposed labels contribute
separately; root forcing changes one of each. -/
theorem coarse_population_relative_bias (r n seen live : ℝ)
    (hr : 0 < r) (hn : 0 < n) (hs : 0 ≤ seen) (hL : 0 ≤ live) (hhalf : seen ≤ n/2) :
    |((r-live)/(n-seen))/(r/n)-1| ≤ 2*(seen/n+live/r) := by
  have hrem : 0 < n-seen := by linarith
  have hden : 0 < (1:ℝ)-(seen/n) := by
    have hh : seen/n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
    linarith
  have he : ((r-live)/(n-seen))/(r/n)-1 =
      (seen/n-live/r)/(1-seen/n) := by
    have hnz : (1:ℝ)-(seen/n) ≠ 0 := hden.ne'
    field_simp [hr.ne',hn.ne',hrem.ne',hnz]
    ring
  rw [he,abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  have h1 : |seen/n-live/r| ≤ seen/n+live/r := by
    have h := abs_sub_le (seen/n) 0 (live/r)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (div_nonneg hs hn.le),
      abs_of_nonneg (div_nonneg hL hr.le)] at h
    exact h
  apply h1.trans
  have hh : seen/n ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  nlinarith [mul_nonneg (show 0 ≤ seen/n+live/r by positivity) (show 0 ≤ 1-2*(seen/n) by linarith)]

/-- Real forced-root plus probe history, using its own known population.
Between roots this is exactly the rate in the membership posterior. -/
theorem actual_history_rate_relative (W : Finset V) (r : ℕ) (zs : List (Observation V))
    (hr : 0 < r) (hn : 0 < W.card)
    (hhalf : 2*(W.card-(traceCursor W r zs).1.card) ≤ W.card) :
    let U := (traceCursor W r zs).1
    let k := (traceCursor W r zs).2
    let seen := W.card-U.card
    let live := r-k
    |((k : ℝ)/U.card)/((r : ℝ)/W.card)-1| ≤
      2*((seen : ℝ)/W.card+(live : ℝ)/r) := by
  let U := (traceCursor W r zs).1
  let k := (traceCursor W r zs).2
  let seen := W.card-U.card
  let live := r-k
  have hS := traceCursor_shrinks W r zs
  have hU : U.card ≤ W.card := card_le_card hS.1
  have hk : k ≤ r := hS.2
  have hh : (seen : ℝ) ≤ (W.card : ℝ)/2 := by
    have hu : 2*(seen : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hhalf
    linarith
  have h := coarse_population_relative_bias (r : ℝ) W.card seen live
    (by exact_mod_cast hr) (by exact_mod_cast hn) (by positivity) (by positivity) hh
  have eU : (W.card : ℝ)-seen = (U.card : ℝ) := by
    dsimp only [seen]
    rw [Nat.cast_sub hU]
    ring
  have ek : (r : ℝ)-live = (k : ℝ) := by
    dsimp only [live]
    rw [Nat.cast_sub hk]
    ring
  rw [eU,ek] at h
  exact h

#print axioms traceCursor_shrinks
#print axioms actual_history_rate_relative
end
end JSP960.CriticalQuery.FixedSample

