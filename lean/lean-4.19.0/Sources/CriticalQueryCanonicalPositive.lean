module

public import CriticalQueryCanonicalChronology
public import CriticalQueryCanonicalScheduleMGF
@[expose] public section

/-!
# Positive canonical one-step masses certify a feasible true observation
Wrong-mode responses and inconsistent batch labels have exactly zero
mass. Positive pop atoms carry the full residual feasibility, not just
the count of positives.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section

theorem map_mass_pos_witness {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : FiniteLaw A) (f : A→B) (b : B) (h : 0<(mapLaw p f).mass b) :
    ∃ a, f a=b ∧ 0<p.mass a := by
  classical
  by_contra! hn
  unfold mapLaw pushMass at h
  simp only at h
  have he : (∑ a, if f a=b then p.mass a else 0)=0 := by
    apply sum_eq_zero
    intro a _
    by_cases hEq : f a=b
    · rw [ite_eq_left hEq]
      exact le_antisymm (hn a hEq) (p.nonneg a)
    · exact ite_eq_right hEq
  rw [he] at h
  exact lt_irrefl _ h

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pop_payload_positive (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card) (z : Arrival (V:=V))
    (h : 0<(arrivalLaw G (.pop x U k hk)).mass z) :
    ∃ S∈U.powersetCard k,z=some (.inl (S∩hostHits G x U)) := by
  classical
  obtain ⟨H,hH,hM⟩ := map_mass_pos_witness (trueReadSubset U k hk (hostHits G x U))
    (fun H : Finset V => (some (Sum.inl H) : Arrival (V:=V))) z h
  obtain ⟨S,hS,hP⟩ := map_mass_pos_witness (retainedSliceLaw U k hk) (fun S=>S∩hostHits G x U) H hM
  have hu : S∈U.powersetCard k := by
    by_cases hn : S∈U.powersetCard k
    · exact hn
    · change 0 < (if S∈U.powersetCard k then 1/((U.powersetCard k).card:ℝ) else 0) at hP
      rw [ite_eq_right hn] at hP
      exact (lt_irrefl _ hP).elim
  exact ⟨S,hu,hH.symm.trans (congrArg (fun H : Finset V => (some (Sum.inl H) : Arrival (V:=V))) hS.symm)⟩

theorem root_payload_positive (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hU : U.Nonempty) (z : Arrival (V:=V)) (h : 0<(arrivalLaw G (.root U hU)).mass z) :
    ∃ x∈U,z=some (.inr x) := by
  classical
  obtain ⟨x,hx,hP⟩ := map_mass_pos_witness (uniformRootLaw U hU)
    (fun x : V => (some (Sum.inr x) : Arrival (V:=V))) z h
  have hu : x∈U := by
    by_cases hn : x∈U
    · exact hn
    · change 0 < (if x∈U then 1/(U.card:ℝ) else 0) at hP
      rw [ite_eq_right hn] at hP
      exact (lt_irrefl _ hP).elim
  exact ⟨x,hu,hx.symm⟩

theorem canonical_positive_active_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (z : Arrival (V:=V)) (hActive : canonicalArrival T≠.inactive)
    (h : 0<(arrivalLaw G (canonicalArrival T)).mass z) :
    ∃ o : Observation V, fifoArrival o=z ∧ modeConsistent G T o ∧
       ∀ ys, feasible (canonicalAdvance G T z).state.unseen (canonicalAdvance G T z).quota ys→
         feasible T.state.unseen T.quota (o::ys) := by
  cases hQ : T.state.queue.current with
  | nil =>
    have hOn : T.state.unseen.Nonempty ∧ 0<T.quota := by
      by_cases hn : T.state.unseen.Nonempty ∧ 0<T.quota
      · exact hn
      · exact (hActive (by simp only [canonicalArrival,hQ,dite_eq_right hn])).elim
    have hMode : canonicalArrival T=.root T.state.unseen hOn.1 := by simp [canonicalArrival,hQ,hOn]
    rw [hMode] at h
    obtain ⟨x,hu,hr⟩ := root_payload_positive G T.state.unseen hOn.1 z h
    have hK : T.quota-1≤(T.state.unseen.erase x).card := by
      have he := card_erase_add_one hu
      have hv := T.valid
      omega
    have hC : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card :=
      ⟨hu,hOn.2,hK⟩
    refine ⟨.restart x,hr.symm,hQ,?_⟩
    intro ys he
    simp only [hr,canonicalAdvance,hQ,dite_eq_left hC,actualRestart] at he
    have hq : T.quota=(T.quota-1)+1 := by omega
    rw [hq,feasible]
    exact ⟨hu,hK,he⟩
  | cons x old =>
    have hMode : canonicalArrival T=.pop x T.state.unseen T.quota T.valid := by simp [canonicalArrival,hQ]
    rw [hMode] at h
    obtain ⟨S,hS,he⟩ := pop_payload_positive G x T.state.unseen T.quota T.valid z h
    let B := hostHits G x T.state.unseen
    let H := S∩B
    have hBU : B⊆T.state.unseen := filter_subset _ _
    obtain ⟨hSU,hSZ⟩ := mem_powersetCard.mp hS
    have hC : H⊆B ∧ H.card≤T.quota ∧ T.quota-H.card≤(T.state.unseen\B).card := by
      refine ⟨inter_subset_right,?_,?_⟩
      · rw [←hSZ]; exact card_le_card inter_subset_left
      · have hh := intersection_quota_batch S T.state.unseen B hBU
        rw [inter_eq_left.mpr hSU,hSZ] at hh
        rw [←hh]
        exact card_le_card inter_subset_right
    have hd : H⊆hostHits G x T.state.unseen ∧ H.card≤T.quota ∧
        T.quota-H.card≤(T.state.unseen\hostHits G x T.state.unseen).card := hC
    refine ⟨.batch B H,he.symm,⟨x,old,hQ,rfl⟩,?_⟩
    intro ys ht
    rw [he] at ht
    change feasible (canonicalAdvance G T (some (.inl H))).state.unseen
      (canonicalAdvance G T (some (.inl H))).quota ys at ht
    simp only [canonicalAdvance,hQ,dite_eq_left hd,actualPop] at ht
    simp only [feasible]
    exact ⟨hBU,hC.1,hC.2.1,T.valid,hC.2.2,ht⟩

#print axioms canonical_positive_active_step
end
end JSP960.CriticalQuery.FixedSample
