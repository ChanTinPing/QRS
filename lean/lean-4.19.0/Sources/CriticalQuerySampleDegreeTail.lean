module

public import CriticalQueryTrueNeighborArrival
@[expose] public section

/-!
# Maximum sample-neighborhood count from exact hypergeometric factorials
This bound holds for any fixed host. One pays only the true bounded
initial expected degree and one finite union over all host labels.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem sample_degree_tail_any_center (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (k m : ℕ) (hk : k≤P.card) (w : V) :
    sliceMean P k (fun S => if m≤(S∩hostHits G w P).card then 1 else 0)≤
      expCoeff ((((hostHits G w P).card):ℝ)*((k:ℝ)/P.card)) m := by
  have h := true_hypergeom_factorial_cap P (hostHits G w P) k m (filter_subset _ _) hk
  apply le_trans _ h
  apply sliceMean_mono
  intro S
  split
  · rename_i hS
    exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos hS))
  · positivity

theorem sample_degree_union_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (k m : ℕ) (hk : k≤P.card) (a : ℝ)
    (hdeg : ∀ w∈P, (((hostHits G w P).card):ℝ)*((k:ℝ)/P.card)≤a) :
    sliceMean P k (fun S => if ∃ w∈P,m≤(S∩hostHits G w P).card then 1 else 0)≤
      (P.card:ℝ)*expCoeff a m := by
  classical
  calc
    _ ≤ sliceMean P k (fun S => ∑ w∈P,if m≤(S∩hostHits G w P).card then 1 else 0) := by
      apply sliceMean_mono
      intro S
      split
      · obtain ⟨w,hw,hv⟩ := ‹∃ w∈P,m≤(S∩hostHits G w P).card›
        have hs := single_le_sum
          (f := fun w => if m≤(S∩hostHits G w P).card then (1:ℝ) else 0)
          (fun w _=>by
            change 0 ≤ (if m≤(S∩hostHits G w P).card then (1:ℝ) else 0)
            split <;> positivity) hw
        simpa only [ite_eq_left hv] using hs
      · exact sum_nonneg fun w hw => by split <;> positivity
    _ = ∑ w∈P,sliceMean P k (fun S => if m≤(S∩hostHits G w P).card then 1 else 0) :=
      sliceMean_sum _ _ _ _
    _ ≤ ∑ _w∈P,expCoeff a m := sum_le_sum fun w hw=>
      (sample_degree_tail_any_center G P k m hk w).trans (expCoeff_mono _ a (by positivity) (hdeg w hw) m)
    _ = _ := by simp [nsmul_eq_mul]

theorem sampled_neighbor_recount (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) (hS : S⊆P) (w : V) :
    S∩hostHits G w P=hostHits G w S := by
  ext x
  simp only [hostHits,mem_inter,mem_filter]
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hS h.1,h.2⟩⟩

#print axioms sample_degree_union_tail
end
end JSP960.CriticalQuery.FixedSample
