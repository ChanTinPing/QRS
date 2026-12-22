module

public import CriticalQueryTotalClipping
public import CriticalQueryOldTripleMomentSplit
public import CriticalQueryClippedQueueRates
@[expose] public section

/-!
# Actual processed-history overcount and its quadratic bill
An exposed site with h old witnesses loses exactly (h−1) repeated
contributions, at most choose(h,2). The latter telescopes as the
number of third incidences among the processed labels.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

def oldHistoryLoss (G : SimpleGraph V) [DecidableRel G.Adj] (P D : Finset V) (x : V) : ℕ :=
  let A := hostHits G x P
  (∑ z∈A,hitsNat G D z)-(A.filter (fun z=>1≤hitsNat G D z)).card

def oldCount (x0 : V) (i : ℕ) : ℕ :=
  oldHistoryLoss G P (C.state i).processed (C.parent x0 i)

def triCharge (x0 : V) (i : ℕ) : ℝ :=
  ∑ z∈hostHits G (C.parent x0 i) P, (hitsNat G (C.state i).processed z |>.choose 2 : ℝ)

def cubicTally (i : ℕ) : ℝ :=
  ∑ z∈P, (hitsNat G (C.state i).processed z |>.choose 3 : ℝ)

omit [Fintype V] in
theorem old_count_le_charge (x0 : V) (i : ℕ) :
    (C.oldCount x0 i:ℝ)≤C.triCharge x0 i := by
  let A := hostHits G (C.parent x0 i) P
  let D := (C.state i).processed

  have hb : (C.oldCount x0 i)≤∑ z∈A,(hitsNat G D z).choose 2 := by
    change (∑ z ∈ A, hitsNat G D z) - (A.filter fun z => 1 ≤ hitsNat G D z).card ≤ _
    have hsum := Finset.sum_le_sum (s := A) (fun z _ => show
      hitsNat G D z ≤ (if 1 ≤ hitsNat G D z then 1 else 0) + (hitsNat G D z).choose 2 from by
        rcases hm : hitsNat G D z with _ | m
        · simp
        · simp only [Nat.succ_le_succ_iff, Nat.zero_le, ite_true, Nat.choose_succ_succ, Nat.choose_one_right]
          omega)
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    omega

  have hc := (Nat.cast_le (α:=ℝ)).2 hb
  push_cast at hc
  exact hc

theorem old_count_uniform (hS : S⊆P) (x0 : V) (i : ℕ) (hi : i∈C.popIndices) (B : ℝ)
    (hB : ∀ x y,x≠y→codegreeOff G y x≤B) (hB0 : 0≤B) :
    (C.oldCount x0 i:ℝ)≤(K:ℝ)*B := by
  let x := C.parent x0 i
  let D := (C.state i).processed
  have hiK := mem_range.mp (mem_filter.mp hi).1
  have hx : x∉D := fun hD=>disjoint_left.mp (C.invariant hS i hiK.le).2.2.2.1
    (List.mem_toFinset.mpr (C.parent_live x0 i hi)) hD
  have hh : (C.oldCount x0 i:ℝ)≤((∑ z∈hostHits G x P,hitsNat G D z : ℕ):ℝ) := by
    exact (Nat.cast_le (α:=ℝ)).2 (Nat.sub_le _ _)
  apply hh.trans
  change ((∑ z∈hostHits G x P,(hostHits G z D).card:ℕ):ℝ)≤_
  rw [twoStep_incidence,Nat.cast_sum]
  have he (y : V) (hy : y∈D) :
    (hostHits G y (hostHits G x P)).card≤(hostHits G y (neighbors G x)).card :=
    card_le_card (filter_subset_filter _ (fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩))
  calc
    _ ≤ ∑ y∈D,((hostHits G y (neighbors G x)).card:ℝ) :=
      sum_le_sum fun y hy=>(Nat.cast_le (α:=ℝ)).2 (he y hy)
    _ = ∑ y∈D,codegreeOff G y x := by
      apply sum_congr rfl
      intro y hy
      have hxy : x≠y := fun h=>hx (h.symm ▸ hy)
      simp [codegreeOff,hxy.symm]
    _ ≤ ∑ _y∈D,B := sum_le_sum fun y hy=>hB x y (fun h=>hx (h.symm ▸ hy))
    _ = (D.card:ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hh' : (D.card:ℝ)≤(K:ℝ) := by
        exact_mod_cast (C.processed_card i hiK.le).trans hiK.le
      exact mul_le_mul_of_nonneg_right hh' hB0

omit [Fintype V] in
theorem step_cubic_tally (hS : S⊆P) (x0 : V) (i : ℕ) (hi : i < K) :
    C.cubicTally (i+1)=C.cubicTally i+
      if i∈C.popIndices then C.triCharge x0 i else 0 := by
  have hh {T F : LiveState V} {o : Observation V} (h : TrueBFSStep G S T o F) :
      (∀ u∈T.processed,u∉oldActive T) →
      (∑ z∈P, (hitsNat G F.processed z |>.choose 3:ℝ)) =
        (∑ z∈P, (hitsNat G T.processed z |>.choose 3:ℝ))+
          if active T.queue≠[] then
            (∑ z∈hostHits G ((active T.queue).headD x0) P, (hitsNat G T.processed z |>.choose 2:ℝ))
          else 0 := by
    intro hL
    cases h with
    | pop x old ho born hn hb =>
      have hQ : active T.queue=x::(old++T.queue.next) := by simp [active,ho]
      have hx : x∉T.processed := fun h=>hL x h (by simp [oldActive,hQ])
      simpa [hQ,hitsNat,actualPop] using processed_triples_growth G P T.processed x hx
    | restart x hE hX hD => simp [hE,actualRestart]
  have hH (hS : S⊆P) := (C.invariant hS i hi.le).2.2.2.1
  -- Even the pre-state disjointness comes from the true FIFO invariant.
  have hp : ∀ u∈(C.state i).processed,u∉oldActive (C.state i) := by
    intro u hu hA
    exact disjoint_left.mp (hH hS) hA hu
  simpa [cubicTally,triCharge,popIndices,hi,parent] using hh (C.transitions i hi) hp

#print axioms old_count_uniform
end
end JSP960.CriticalQuery.FixedSample.TrueChronology
