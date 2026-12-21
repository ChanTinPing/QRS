module

public import BookPrivateCavitySameMReservoirRatioProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E K : Type*} [DecidableEq E]

def Admissible (Δ : ℕ) (L : Finset E) (A : Finset K) (C : K→Finset E) : Prop :=
  (∀ k∈A,(C k).Nonempty ∧ C k⊆L ∧ (C k).card≤3) ∧
  ∀ v∈L,incidence A C v≤Δ

theorem incidence_subset (A B : Finset K) (C : K→Finset E) (h : A⊆B) (v : E) :
    incidence A C v ≤ incidence B C v := by
  apply Finset.card_le_card
  intro k hk
  obtain ⟨ha,hm⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨h ha,hm⟩

theorem admissible_subset {Δ : ℕ} {L : Finset E} {A B : Finset K} {C : K→Finset E}
    (h : Admissible Δ L A C) (hB : B⊆A) : Admissible Δ L B C :=
  ⟨fun k hk => h.1 k (hB hk),
    fun v hv => (incidence_subset _ _ _ hB v).trans (h.2 v hv)⟩

theorem admissible_zero {Δ : ℕ} {L : Finset E} {A : Finset K} {C : K→Finset E}
    (h : Admissible Δ L A C) (v : E) : Admissible Δ (L.erase v) (zeroConstraints A C v) C := by
  constructor
  · intro k hk
    obtain ⟨ha,hnot⟩ := Finset.mem_filter.mp hk
    obtain ⟨he,hs,hc⟩ := h.1 k ha
    exact ⟨he,fun x hx => Finset.mem_erase.mpr ⟨fun hh => hnot (hh ▸ hx),hs hx⟩,hc⟩
  · intro w hw
    exact (incidence_zero_le A C v w).trans (h.2 w (Finset.mem_of_mem_erase hw))

theorem admissible_one {Δ : ℕ} {L : Finset E} {A : Finset K} {C : K→Finset E}
    (h : Admissible Δ L A C) (v : E) (hV : Compatible A C {v}) :
    Admissible Δ (L.erase v) A (oneConstraints C v) := by
  constructor
  · intro k hk
    obtain ⟨_,hs,hc⟩ := h.1 k hk
    unfold oneConstraints
    have he : ((C k).erase v).Nonempty := by
      by_contra hn
      have hn' := Finset.not_nonempty_iff_eq_empty.mp hn
      apply hV k hk
      intro x hx
      by_contra hx'
      have hne : x≠v := fun e => hx' (Finset.mem_singleton.mpr e)
      have he := Finset.mem_erase.mpr ⟨hne,hx⟩
      rw [hn'] at he
      exact Finset.not_mem_empty x he
    exact ⟨he,fun x hx => Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,hs (Finset.mem_of_mem_erase hx)⟩,
      Finset.card_erase_le.trans hc⟩
  · intro w hw
    exact (incidence_one_le A C v w).trans (h.2 w (Finset.mem_of_mem_erase hw))

theorem partition_congr_constraints (L : Finset E) (A : Finset K) (C C': K→Finset E)
    (z : E→ℂ) (h : ∀ k∈A,C k=C' k) :
    partition L A C z=partition L A C' z := by
  unfold partition
  refine Finset.sum_congr rfl fun S _ => ?_
  have hp : Compatible A C S ↔ Compatible A C' S := by
    unfold Compatible
    exact ⟨fun hf k hk => by rw [←h k hk]; exact hf k hk,
      fun hf k hk => by rw [h k hk]; exact hf k hk⟩
  simp [hp]

theorem partition_empty_constraint (L : Finset E) (A : Finset K) (C : K→Finset E)
    (z : E→ℂ) (k : K) (hk : k∈A) (h0 : C k=∅) :
    partition L A C z=0 := by
  unfold partition
  refine Finset.sum_eq_zero fun S _ => ?_
  have hn : ¬ Compatible A C S := by
    intro h
    apply h k hk
    simp [h0]
  simp [hn]

theorem one_hit_infeasible (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→ℂ) (v : E)
    (h : ¬ Compatible A C {v}) : partition (L.erase v) A (oneConstraints C v) z=0 := by
  simp only [Compatible,not_forall,not_not] at h
  obtain ⟨k,hk,hs⟩ := h
  apply partition_empty_constraint _ _ _ _ k hk
  ext x
  constructor
  · intro hx
    have hne : x≠v := Finset.ne_of_mem_erase hx
    exact (hne (Finset.mem_singleton.mp (hs (Finset.mem_of_mem_erase hx)))).elim
  · simp

theorem pinnedPartition_single (L : Finset E) (A : Finset K) (C : K→Finset E) (z : E→ℂ) (v : E)
    (hv : v∈L) :
    pinnedPartition L A C {v} z=z v*partition (L.erase v) A (oneConstraints C v) z := by
  rw [pinnedPartition_pin L A C {v} z v hv (Finset.mem_singleton_self _)]
  simp [pinnedPartition_empty]

end JSP960.BookPrivateCavity.SameM.Reservoir
