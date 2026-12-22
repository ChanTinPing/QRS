module

public import CriticalQueryTruePhysicalVisibleLatch
@[expose] public section

/-! Turning host empirical squared-degree tails into a bound on the
actually selected, shorter processed sequence. The adaptively processed
labels are never treated as a separate uniform sample. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_canonical_processed_energy_tail
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (r : ℕ) (hr : r≤P.card) (K : ℕ) (hKr : K≤r)
    (f : V→ℝ) (h0 : ∀ x,0≤f x) (t b : ℝ) (ht : 0≤t) (hb : 0<b) :
    let T := initCanonical P r hr
    let Law := canonicalPathLaw G T K []
    probability Law (fun tr=>
      t*(K:ℝ)+b<∑ x∈(truePathCursor G T K tr K).state.processed,f x)≤
      (((r:ℝ)/P.card)*(∑ x∈P,topTail f t x))/b := by
  classical
  dsimp only
  let T := initCanonical P r hr
  let Law := canonicalPathLaw G T K []
  let good := fun S : Finset V=>(∑ x∈S,topTail f t x)≤b
  let feasible := fun tr : Path (Arrival (V:=V)) K=>
    ∃ S,0<(jointSampleCanonical G P r hr K).mass (S,tr) ∧ good S
  have hTail := sample_gate_transfers_to_canonical_tape G P r hr K hKr good
  have hTail' := fixed_slice_weighted_energy_tail P r hr (topTail f t)
    (fun x=>by unfold topTail; split; exact h0 x; exact le_rfl) b hb
  have hh := hTail.trans (show
     sliceMean P r (fun S=>if ¬good S then 1 else 0)≤_ by
      refine (sliceMean_mono P r _ _ (fun S=>?_)).trans hTail'
      by_cases h : good S
      · rw [ite_eq_right (not_not_intro h),ite_eq_right (not_lt.mpr h)]
      · rw [ite_eq_left h,ite_eq_left (lt_of_not_ge h)])
  apply le_trans ?_ hh
  apply probability_mono
  intro tr hBad hGood
  obtain ⟨S,hPos,hg⟩ := hGood
  obtain ⟨hSS,C,hEnd,_⟩ := true_joint_path_chronology G P r hr K hKr S tr hPos
  have hSub : (C.state K).processed⊆S :=
    fun x hx=>C.retained_subset (mem_powersetCard.mp hSS).1 K (le_refl K) (mem_union_left _ hx)
  have hBnd := tail_subset_splitting f h0 t ht S (C.state K).processed hSub K (C.processed_card K (le_refl K))
  have hFin : (C.state K)=(truePathCursor G T K tr K).state := by
    rw [truePathCursor,dite_eq_right (Nat.lt_irrefl K)]
    exact hEnd
  rw [hFin] at hBnd
  have hOk : (∑ x∈S,topTail f t x)≤b := hg
  exact not_lt_of_ge (hBnd.trans (add_le_add_right hOk _)) hBad

#print axioms actual_canonical_processed_energy_tail
end
end JSP960.CriticalQuery.FixedSample
