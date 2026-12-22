module

public import CriticalQueryFixedSampleMarks
public import CriticalQueryFixedSampleColors
@[expose] public section

/-!
# Actual marked terminal-host batch after a complete fine transcript

The model here observes the literal retained-label answers and roots. The
reported child/mark counters are a deterministic projection. The result
below is an exact joint one-step law for the retained child count and all
its single-old-endpoint bins, conditional on the full fine transcript.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V J : Type*} [DecidableEq V]

/-- State of the unqueried pool and positive quota determined by the fine
transcript. Rejected labels never reenter the pool. -/
def traceCursor : Finset V → ℕ → List (Observation V) → Finset V × ℕ
  | U,k,[] => (U,k)
  | U,k,.batch B H :: zs => traceCursor (U \ B) (k - H.card) zs
  | U,k,.restart x :: zs => traceCursor (U.erase x) (k-1) zs

omit [DecidableEq V] in
theorem sliceMean_one (U : Finset V) (k : ℕ) (hk : k ≤ U.card) :
    sliceMean U k (fun _ => 1) = 1 := by
  have hn : 0 < (U.powersetCard k).card := by
    rw [card_powersetCard]
    exact Nat.choose_pos hk
  have hr : (0 : ℝ) < (U.powersetCard k).card := by exact_mod_cast hn
  rw [sliceMean, sum_const, nsmul_eq_mul, mul_one, div_self hr.ne']

theorem lazyWeight_factor (f : Finset V → ℝ) (U : Finset V) (k : ℕ)
    (zs : List (Observation V)) (hz : feasible U k zs) :
    lazyWeight f U k zs =
      lazyWeight (fun _ => 1) U k zs *
        sliceMean (traceCursor U k zs).1 (traceCursor U k zs).2 f := by
  induction zs generalizing U k with
  | nil =>
    have hk : k ≤ U.card := by simpa only [feasible] using hz
    simp only [lazyWeight, traceCursor, sliceMean_one U k hk, one_mul]
  | cons z zs ih =>
    cases z with
    | batch B H =>
      simp only [feasible] at hz
      simp only [lazyWeight, traceCursor, ih (U \ B) _ hz.2.2.2.2.2, mul_assoc]
    | restart x =>
      cases k with
      | zero => simp [feasible] at hz
      | succ k =>
        simp only [feasible] at hz
        simp only [lazyWeight, traceCursor, Nat.add_sub_cancel,
          ih (U.erase x) k hz.2.2, mul_assoc]

/-- Conditional on a possible complete fine history of the real retained
set experiment, the entire residual law is the new uniform finite slice. -/
theorem eager_posterior (f : Finset V → ℝ) (U : Finset V) (k : ℕ)
    (zs : List (Observation V)) (hz : feasible U k zs)
    (hp : sliceMean U k (eagerWeight (fun _ => 1) zs) ≠ 0) :
    sliceMean U k (eagerWeight f zs) /
      sliceMean U k (eagerWeight (fun _ => 1) zs) =
      sliceMean (traceCursor U k zs).1 (traceCursor U k zs).2 f := by
  have h := lazyWeight_factor f U k zs hz
  rw [eager_eq_lazy f U k zs hz, h, ← eager_eq_lazy (fun _ => 1) U k zs hz]
  exact mul_div_cancel_left₀ _ hp

/-- Outer none = no fresh host edge from the current parent; inner none =
a queried node with zero or multiple old neighbors; some (some j) = one older
endpoint, in bin j. This color is evaluated from the actual fixed host. -/
noncomputable def markedColor (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (old : Finset V) (bin : V → J) (z : V) : Option (Option J) :=
  if G.Adj x z then
    some (if h : (hostHits G z old).card = 1 then
      some (bin (card_eq_one.mp h).choose) else none)
  else none
noncomputable section

omit [DecidableEq V] in
/-- Every bin corresponds to the genuine, actually queried unique-older-endpoint
label set, rather than to fabricated independent mark bits. -/
theorem colorClass_markedColor (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq J] (x : V) (U old : Finset V) (bin : V → J) (j : J) :
    colorClass (markedColor G x old bin) U (some (some j)) =
      singleMarked G x U old bin j := by
  ext z
  have hs : z ∈ singleMarked G x U old bin j ↔
      (z ∈ U ∧ G.Adj x z) ∧ ((hostHits G z old).card = 1 ∧ j ∈ (hostHits G z old).image bin) := by
    constructor
    · intro hz
      have hz' := Finset.mem_filter.mp (show z ∈ (hostHits G x U).filter
        (fun a => (hostHits G a old).card = 1 ∧ j ∈ (hostHits G a old).image bin) from hz)
      exact ⟨Finset.mem_filter.mp (show z ∈ U.filter (fun a => G.Adj x a) from hz'.1),hz'.2⟩
    · intro hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hz.1,hz.2⟩
  rw [hs]
  unfold colorClass
  rw [Finset.mem_filter]
  by_cases he : G.Adj x z
  · by_cases h : (hostHits G z old).card = 1
    · let y := (card_eq_one.mp h).choose
      have hy : hostHits G z old = {y} := (card_eq_one.mp h).choose_spec
      have him : j ∈ (hostHits G z old).image bin ↔ bin y = j := by
        rw [hy, image_singleton, mem_singleton, eq_comm]
      change (z ∈ U ∧ markedColor G x old bin z = _) ↔
        (z ∈ U ∧ G.Adj x z) ∧ ((hostHits G z old).card = 1 ∧
          j ∈ (hostHits G z old).image bin)
      simp [markedColor,he,h,him,y]
    · change (z ∈ U ∧ markedColor G x old bin z = _) ↔
        (z ∈ U ∧ G.Adj x z) ∧ ((hostHits G z old).card = 1 ∧
          j ∈ (hostHits G z old).image bin)
      simp [markedColor,he,h]
  · simp [markedColor,he]

theorem colorClass_unqueried (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq J] (x : V) (U old : Finset V) (bin : V → J) :
    colorClass (markedColor G x old bin) U none = U \ hostHits G x U := by
  ext z
  simp only [colorClass, hostHits, mem_filter, mem_sdiff]
  by_cases he : G.Adj x z <;> simp [markedColor, he]

/-- Conditional law of the exact true marked batch. The single unqueried
category is fixed by the quota minus the total offspring count; all actual
old-active bin counts are jointly included. The call may use deletionHost
of the terminalGraph in the original uniform priority ranking. -/
theorem actual_marked_batch_after_trace (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype J] [DecidableEq J] (x : V) (old : Finset V) (bin : V → J)
    (W : Finset V) (r : ℕ) (zs : List (Observation V)) (hz : feasible W r zs)
    (hp : sliceMean W r (eagerWeight (fun _ => 1) zs) ≠ 0)
    (hist : Option (Option J) → ℕ) (hk : ∑ j, hist j = (traceCursor W r zs).2) :
    let color := markedColor G x old bin
    let f := fun S => if ∀ j, (colorClass color S j).card = hist j then (1 : ℝ) else 0
    sliceMean W r (eagerWeight f zs) / sliceMean W r (eagerWeight (fun _ => 1) zs) =
      ((∏ j, (colorClass color (traceCursor W r zs).1 j).card.choose (hist j) : ℕ) : ℝ) /
        (traceCursor W r zs).1.card.choose (traceCursor W r zs).2 := by
  dsimp only
  rw [eager_posterior _ W r zs hz hp]
  exact colorSlice_probability _ _ _ _ hk

#print axioms eager_posterior
#print axioms colorClass_markedColor
#print axioms actual_marked_batch_after_trace
end
end JSP960.CriticalQuery.FixedSample

