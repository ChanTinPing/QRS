module

public import BookPrivateCavitySameMStaticTrueDegreeGateTripleCutEvent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_trackingHit_zero_if_closed_true (T : Finset Offer) (F : Finset Edge)
    (stop Q inv : TrackingState→Prop) (hQ : ∀ z,inv z→¬Q z)
    (hStay : ∀ z q,inv z→q∈ordinaryChoices T z.graph F→inv (trackingNext T F z q))
    (n : ℕ) (z : TrackingState) (hz : inv z) :
    trackingHit T F stop Q n z=0 := by
  induction n generalizing z with
  | zero=>simp [trackingHit_zero,trackingBit,hQ z hz]
  | succ n ih =>
    by_cases h : stop z ∨ ¬(ordinaryChoices T z.graph F).Nonempty
    · exact trackingHit_stop _ _ _ _ _ _ (hQ z hz) h
    · push Not at h
      rw [trackingHit_go _ _ _ _ _ _ (hQ z hz) h.1 h.2]
      simp only [sum_eq_zero (fun q hq=>ih _ (hStay z q hz hq)),zero_div]

theorem degree_gate_graph_monotone_bad_at_cut (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState→Prop) (bad : Graph→Prop)
    (hMono : ∀ G H,(∀ e∈G,e∈H)→bad G→bad H)
    (c k m : ℕ) (z : TrackingState) (hIdx : z.index+k=c) :
    trackingHit T F stop (fun z=>c≤z.index ∧ bad z.graph) (m+k) z=
      trackingHit T F stop (fun z=>z.index=c ∧ bad z.graph) k z := by
  induction k generalizing z with
  | zero =>
    have he : z.index=c := by simpa using hIdx
    by_cases hB : bad z.graph
    · rw [trackingHit_now T F stop _ _ z ⟨he.ge,hB⟩, trackingHit_now T F stop _ _ z ⟨he,hB⟩]
    · have hZero : trackingHit T F stop (fun z=>c≤z.index ∧ bad z.graph) (m+0) z=0 :=
        degree_gate_trackingHit_zero_if_closed_true T F stop _ (fun z=>¬bad z.graph)
          (fun _ hg hh=>hg hh.2)
          (fun z q h _ hNext=>h (hMono _ _ (fun _ he=>mem_of_mem_remove he) hNext)) (m+0) z hB
      rw [hZero,trackingHit_zero]
      simp [trackingBit,he,hB]
  | succ k ih =>
    have hlo : z.index<c := by omega
    have hQ : ¬(c≤z.index ∧ bad z.graph) := fun h=>Nat.not_le_of_gt hlo h.1
    have hQ' : ¬(z.index=c ∧ bad z.graph) := fun h=>Nat.ne_of_lt hlo h.1
    by_cases hS : stop z ∨ ¬(ordinaryChoices T z.graph F).Nonempty
    · rw [trackingHit_stop _ _ _ _ _ _ hQ hS,trackingHit_stop _ _ _ _ _ _ hQ' hS]
    · push Not at hS
      have hNe : (ordinaryChoices T z.graph F).Nonempty := hS.2
      rw [Nat.add_succ,trackingHit_go _ _ _ _ _ _ hQ hS.1 hNe,
        trackingHit_go _ _ _ _ _ _ hQ' hS.1 hNe]
      congr 1
      apply sum_congr rfl
      intro q _
      apply ih
      simp only [trackingNext] at *
      omega

theorem degree_gate_graph_monotone_before_stop_bad_at_cut (T : Finset Offer) (F : Finset Edge)
    (stop : TrackingState→Prop) (bad : Graph→Prop)
    (hMono : ∀ G H,(∀ e∈G,e∈H)→bad G→bad H)
    (c k m : ℕ) (z : TrackingState) (hIdx : z.index+k=c) :
    trackingHit T F stop (fun z=>c≤z.index ∧ ¬stop z ∧ bad z.graph) (m+k) z=
      trackingHit T F stop (fun z=>z.index=c ∧ ¬stop z ∧ bad z.graph) k z := by
  induction k generalizing z with
  | zero =>
    have he : z.index=c := by simpa using hIdx
    by_cases hStop : stop z
    · rw [trackingHit_stop T F stop _ _ _ (fun h=>h.2.1 hStop) (Or.inl hStop),
        trackingHit_stop T F stop _ _ _ (fun h=>h.2.1 hStop) (Or.inl hStop)]
    by_cases hB : bad z.graph
    · rw [trackingHit_now T F stop _ _ z ⟨he.ge,hStop,hB⟩, trackingHit_now T F stop _ _ z ⟨he,hStop,hB⟩]
    · have hZero : trackingHit T F stop (fun z=>c≤z.index ∧ ¬stop z ∧ bad z.graph) (m+0) z=0 :=
        degree_gate_trackingHit_zero_if_closed_true T F stop _ (fun z=>¬bad z.graph)
          (fun _ hg hh=>hg hh.2.2)
          (fun z q h _ hNext=>h (hMono _ _ (fun _ he=>mem_of_mem_remove he) hNext)) (m+0) z hB
      rw [hZero,trackingHit_zero]
      simp [trackingBit,he,hB]
  | succ k ih =>
    have hlo : z.index<c := by omega
    have hQ : ¬(c≤z.index ∧ ¬stop z ∧ bad z.graph) := fun h=>Nat.not_le_of_gt hlo h.1
    have hQ' : ¬(z.index=c ∧ ¬stop z ∧ bad z.graph) := fun h=>Nat.ne_of_lt hlo h.1
    by_cases hS : stop z ∨ ¬(ordinaryChoices T z.graph F).Nonempty
    · rw [trackingHit_stop _ _ _ _ _ _ hQ hS,trackingHit_stop _ _ _ _ _ _ hQ' hS]
    · push Not at hS
      have hNe : (ordinaryChoices T z.graph F).Nonempty := hS.2
      rw [Nat.add_succ,trackingHit_go _ _ _ _ _ _ hQ hS.1 hNe,
        trackingHit_go _ _ _ _ _ _ hQ' hS.1 hNe]
      congr 1
      apply sum_congr rfl
      intro q _
      apply ih
      simp only [trackingNext] at *
      omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
