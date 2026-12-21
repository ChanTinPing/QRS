module

public import CriticalQueryVisibleFIFO
public import CriticalQueryAdaptiveBinBudget
public import CriticalQueryCodegreeCentering
public import CriticalQueryRareNearFar
@[expose] public section

/-!
# From the full host codegree columns to genuine clipped FIFO bin rates
The parent-to-active pair count uses the full hidden host. Its comparison
with the true fresh candidate counts charges previous exposures and
multiply tagged candidates through the nonnegative rare ledger, once.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem rawBin_full_codegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (old : Finset V) (hx : x∉old) (bin : V→J) (j : J) :
    ((rawBin G (neighbors G x) old bin j : ℕ) : ℝ) =
      ∑ y ∈ colorClass bin old j, codegreeOff G y x := by
  unfold rawBin
  have hcol (z : V) : colorClass bin (hostHits G z old) j =
      hostHits G z (colorClass bin old j) := by
    ext y
    simp only [colorClass,hostHits,mem_filter]
    tauto
  simp only [hcol]
  rw [twoStep_incidence, Nat.cast_sum]
  apply sum_congr rfl
  intro y hy
  have hne : y≠x := fun he => hx (he ▸ (mem_filter.mp hy).1)
  simp [codegreeOff,hne]

omit [Fintype V] [Fintype J] [DecidableEq J] in
theorem fifo_weight_finset (f : V→ℝ) (L : List V) (h : L.Nodup) :
    weight f L = ∑ z ∈ L.toFinset, f z := by
  induction L with
  | nil => simp [weight]
  | cons z L ih =>
    have ⟨hz,ht⟩ := List.nodup_cons.mp h
    simp only [weight,List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [sum_insert (by simpa using hz),← ih ht]
    rfl

omit [Fintype J] in
/-- No independent masks or private reselection: the slots supplied here
are the exact disjoint FIFO intervals from the actual active queue. -/
theorem rawBin_as_queue_slots (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (old : Finset V) (hx : x∉old) (bin : V→J) (slots : J→List V)
    (hslot : ∀ j, (slots j).toFinset = colorClass bin old j)
    (hn : ∀ j, (slots j).Nodup) (j : J) :
    ((rawBin G (neighbors G x) old bin j : ℕ) : ℝ) =
      weight (fun y => codegreeOff G y x) (slots j) := by
  rw [fifo_weight_finset _ _ (hn j),hslot,rawBin_full_codegree G x old hx]

/-- Actual fresh-sample rates versus the deterministic size-calibrated
FIFO reference. This is the direct statement combining (a) full-column
signed error in the actual bins, (b) exact remaining quota, and
(c) the previously accumulated near/far old-exposure ledger. -/
theorem actual_clipped_queue_rates (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U old : Finset V) (hx : x∉old) (bin : V→J) (slots : J→List V)
    (hslot : ∀ j, (slots j).toFinset = colorClass bin old j)
    (hn : ∀ j, (slots j).Nodup) (k : ℕ) (hk : k≤U.card)
    (p c : ℝ) (hc : 0≤c) :
    let q : ℝ := (k:ℝ)/U.card
    let C := neighbors G x
    let δ := (∑ z∈C, (hostHits G z old).card) -
      ((hostHits G x U).filter (fun z => 1≤(hostHits G z old).card)).card
    (∑ j, |sliceMean U k (fun S => ((S ∩ singleMarked G x U old bin j).card:ℝ)) -
      p*c*(slots j).length|) ≤
      q*(∑ j, |weight (fun y => codegreeOff G y x) (slots j)-c*(slots j).length|) +
      |q-p| * c*(∑ j, ((slots j).length:ℝ)) + 2*q*δ := by
  dsimp only
  let C := neighbors G x
  let q : ℝ := (k:ℝ)/U.card
  let target := fun j : J => p*c*(slots j).length
  have hC : hostHits G x U ⊆ C := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  apply (actual_clipped_rate_compare G x U C old bin k hk hC target).trans
  change (∑ j, |q*rawBin G C old bin j-target j|) + _ ≤ _
  apply add_le_add_right
  simp_rw [show ∀ j, ((rawBin G C old bin j : ℕ):ℝ) =
      weight (fun y => codegreeOff G y x) (slots j) from
    rawBin_as_queue_slots G x old hx bin slots hslot hn]
  exact Poissonization.bin_quota_shift _ _ q p c (by dsimp [q]; positivity) hc (fun _ => by positivity)

#print axioms rawBin_full_codegree
#print axioms actual_clipped_queue_rates
end
end JSP960.CriticalQuery.FixedSample
