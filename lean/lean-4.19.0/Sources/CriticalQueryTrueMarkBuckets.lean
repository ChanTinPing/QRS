module

public import CriticalQueryClippedQueueRates
public import CriticalQueryActualColorReadout
@[expose] public section

/-!
# Actual histogram matching: the reference warm-start rates are the true bins
The color projection from the queried label list groups precisely the
genuine newborns with one older endpoint. There is no independent copy
of the old queue and no separate event of seeing the same endpoint.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Poissonization
noncomputable section
variable {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

theorem bucketSize_of_queryList (xs : List V) (hn : xs.Nodup) (col : V→I) (i : I) :
    bucketSize (fun j : Fin xs.length => col (xs.get j)) i =
      (colorClass col xs.toFinset i).card := by
  let f : {j : Fin xs.length // col (xs.get j)=i} →
      {z // z∈colorClass col xs.toFinset i} := fun w =>
    ⟨xs.get w.1,mem_filter.mpr ⟨List.mem_toFinset.mpr (xs.get_mem _),w.2⟩⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact hn.get_inj_iff.mp (congrArg Subtype.val hab)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨k,hk⟩ := List.get_of_mem (List.mem_toFinset.mp (mem_filter.mp z.2).1)
    refine ⟨⟨k,?_⟩,Subtype.ext hk⟩
    rw [hk]
    exact (mem_filter.mp z.2).2
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  exact he.trans (Fintype.card_coe _)

def actualNeighborColor (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (old : Finset V) (bin : V→I) (z : V) : Option I :=
  (markedColor G x old bin z).getD none

omit [DecidableEq V] [Fintype I] in
theorem actual_color_singleMarked (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U old : Finset V) (bin : V→I) (j : I) :
    colorClass (actualNeighborColor G x old bin) (hostHits G x U) (some j) =
      singleMarked G x U old bin j := by
  rw [← colorClass_markedColor G x U old bin j]
  ext z
  simp only [colorClass, Finset.mem_filter]
  change (z ∈ hostHits G x U ∧ (markedColor G x old bin z).getD none = some j) ↔
    (z ∈ U ∧ markedColor G x old bin z = some (some j))
  have hz : z ∈ hostHits G x U ↔ z ∈ U ∧ G.Adj x z := Finset.mem_filter
  rw [hz]
  by_cases ha : G.Adj x z
  · simp only [ha, and_true, markedColor, ite_true, Option.getD_some, Option.some.injEq]
  · simp [ha, markedColor]



theorem actual_bucket_rate_is_true_tag_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U old : Finset V) (bin : V→I) (xs : List V)
    (hn : xs.Nodup) (hxs : xs.toFinset=hostHits G x U) (k : ℕ) (hk : k≤U.card) (j : I) :
    let c := fun i : Fin xs.length => actualNeighborColor G x old bin (xs.get i)
    let q : ℝ := (k:ℝ)/U.card
    (bucketSize c (some j):ℝ)*q =
      sliceMean U k (fun S => ((S ∩ singleMarked G x U old bin j).card:ℝ)) := by
  dsimp only
  rw [bucketSize_of_queryList _ hn,hxs,actual_color_singleMarked]
  exact (sliceMean_inter U _ k ((filter_subset _ _).trans (filter_subset _ _)) hk).symm

/-- Actual source color rates can be plugged directly into the proven
complete real-batch Hellinger theorem after the signed codegree and rare
clipping estimates. The equality above identifies the correct real law
rather than a count surrogate. -/
theorem actual_poisson_bucket_mark_rate_budget [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U old : Finset V) (hx : x∉old) (bin : V→I) (slots : I→List V)
    (hslot : ∀ j, (slots j).toFinset = colorClass bin old j)
    (hsn : ∀ j, (slots j).Nodup) (k : ℕ) (hk : k≤U.card)
    (p c : ℝ) (hc : 0≤c) (xs : List V) (hn : xs.Nodup)
    (hxs : xs.toFinset = hostHits G x U) :
    let q : ℝ := (k:ℝ)/U.card
    let f := fun i : Fin xs.length => actualNeighborColor G x old bin (xs.get i)
    let C := neighbors G x
    let δ := (∑ z∈C, (hostHits G z old).card) -
      ((hostHits G x U).filter (fun z => 1≤(hostHits G z old).card)).card
    (∑ j, |(bucketSize f (some j):ℝ)*q - p*c*(slots j).length|) ≤
      q*(∑ j, |weight (fun y => codegreeOff G y x) (slots j)-c*(slots j).length|) +
      |q-p| * c*(∑ j, ((slots j).length:ℝ)) + 2*q*δ := by
  dsimp only
  simp_rw [actual_bucket_rate_is_true_tag_mean G x U old bin xs hn hxs k hk]
  exact actual_clipped_queue_rates G x U old hx bin slots hslot hsn k hk p c hc

#print axioms bucketSize_of_queryList
#print axioms actual_bucket_rate_is_true_tag_mean
#print axioms actual_poisson_bucket_mark_rate_budget
end
end JSP960.CriticalQuery.FixedSample
