module

public import RemovalTerminalLawEarlyTrackingBFLMomentOuterCutoff
public import RemovalTerminalLawEarlyTrackingInducedHorizon
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem unprotected_choices_exact (T : Finset Offer) (g : Graph) :
    ordinaryChoices T g ∅=liveProposals T g := by
  ext u
  simp [ordinaryChoices,liveProposals,touches]

theorem guardedHostMean_eq_hit_exact_index (T : Finset Offer)
    (good : ℕ→Graph→Prop) (P : Graph→Prop) (j n : ℕ)
    (s : TrackingState) (hj : s.index+n=j) :
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => z.index=j ∧ good z.index z.graph ∧ P z.graph) n s =
    guardedHostMean T good (fun G => if P G then 1 else 0) n s.index s.graph := by
  induction n generalizing s with
  | zero =>
    have H : s.index=j := by omega
    simp [trackingHit,trackingExpect_zero,trackingBit,guardedHostMean,H,ite_and]
  | succ n ih =>
    let stop := fun z : TrackingState => ¬good z.index z.graph
    let hit := fun z : TrackingState => z.index=j ∧ good z.index z.graph ∧ P z.graph
    have hno : ¬hit s := by
      intro H
      have H' : s.index=j := H.1
      omega
    by_cases hn : good s.index s.graph
    · by_cases hA : (ordinaryChoices T s.graph ∅).Nonempty
      · rw [trackingHit_go T ∅ stop hit n s hno (by simpa [stop] using hn) hA,
          guardedHostMean,ite_eq_left hn]
        simp only [unprotected_choices_exact]
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        have hstep : (trackingNext T ∅ s u).index+n=j := by
          change s.index+1+n=j
          omega
        exact ih _ hstep
      · have hE : liveProposals T s.graph=∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rwa [←unprotected_choices_exact]
        rw [trackingHit_stop T ∅ stop hit (n+1) s hno (Or.inr hA),guardedHostMean,ite_eq_left hn,hE]
        simp
    · rw [trackingHit_stop T ∅ stop hit (n+1) s hno (Or.inl hn),guardedHostMean,ite_eq_right hn]

theorem guardedHostMean_union_time_pin {I : Type*} (T : Finset Offer)
    (good : ℕ→Graph→Prop) (P : ℕ→I→Graph→Prop) (C : Finset I)
    (n : ℕ) (s : TrackingState) (hs : s.index=0) (ε : ℝ)
    (htail : ∀ j≤n,∀ c∈C,
      guardedHostMean T good (fun G => if P j c G then 1 else 0) j 0 s.graph≤ε) :
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => ∃ ix∈Finset.range (n+1) ×ˢ C,
        z.index=ix.1 ∧ good z.index z.graph ∧ P ix.1 ix.2 z.graph) n s≤
      (n+1:ℝ)*(C.card:ℝ)*ε := by
  classical
  let S := Finset.range (n+1) ×ˢ C
  let H (ix : ℕ×I) (z : TrackingState) := z.index=ix.1 ∧ good z.index z.graph ∧ P ix.1 ix.2 z.graph
  apply (trackingHit_union S T ∅ _ H n s).trans
  have hb (ix : ℕ×I) (hx : ix∈S) :
      trackingHit T ∅ (fun z => ¬good z.index z.graph) (H ix) n s≤ε := by
    obtain ⟨hj,hxC⟩ := Finset.mem_product.mp hx
    have hle : ix.1≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hhit : ∀ z, H ix z → z.index ≤ ix.1 := fun _ hh => hh.1.le
    have hc1 := trackingHit_accepted_cutoff T ∅ (fun z => ¬good z.index z.graph)
      (H ix) ix.1 hhit ix.1 n s hle (by omega)
    have hc2 := trackingHit_accepted_cutoff T ∅ (fun z => ¬good z.index z.graph)
      (H ix) ix.1 hhit ix.1 ix.1 s le_rfl (by omega)
    rw [hc1,←hc2]
    have hg := guardedHostMean_eq_hit_exact_index T good (P ix.1 ix.2) ix.1 ix.1 s (by omega)
    exact hg.trans_le (by rw [hs]; exact htail _ hle _ hxC)
  calc
    _ ≤ ∑ _ix∈S,ε := Finset.sum_le_sum hb
    _ = _ := by simp [S,Finset.sum_const,nsmul_eq_mul,Finset.card_product,Finset.card_range,mul_assoc]

theorem trackingHit_le_one (T : Finset Offer) (F : Finset Edge)
    (G P : TrackingState→Prop) (n : ℕ) (s : TrackingState) : trackingHit T F G P n s≤1 := by
  induction n generalizing s with
  | zero => rw [trackingHit_zero]; unfold trackingBit; split <;> norm_num
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F G P _ _ hp]
    by_cases hG : G s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F G P _ _ hp hG]
      norm_num
    have hA : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F G P _ _ hp (by tauto) hA]
    have hcard : (0:ℝ)<(ordinaryChoices T s.graph F).card := by exact_mod_cast Finset.card_pos.mpr hA
    apply (div_le_iff₀ hcard).mpr
    simpa [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum (fun u (_ : u∈ordinaryChoices T s.graph F) => ih (trackingNext T F s u)))

/-- Excluding an auxiliary bad event only loses its own hitting
probability on the original guarded process, even if it occurs at the
same accepted step as the target event. -/
theorem trackingHit_split_new_guard (T : Finset Offer) (F : Finset Edge)
    (G P Q : TrackingState→Prop) (n : ℕ) (s : TrackingState) :
    trackingHit T F G P n s≤
      trackingHit T F (fun z => G z ∨ Q z) P n s+trackingHit T F G Q n s := by
  induction n generalizing s with
  | zero =>
    rw [trackingHit_zero,trackingHit_zero,trackingHit_zero]
    have H : 0≤trackingBit Q s := by unfold trackingBit; split <;> norm_num
    exact le_add_of_nonneg_right H
  | succ n ih =>
    by_cases hs : P s
    · rw [trackingHit_now T F G P _ _ hs,trackingHit_now T F _ P _ _ hs]
      exact le_add_of_nonneg_right (trackingHit_nonneg T F G Q _ _)
    by_cases hq : Q s
    · rw [trackingHit_now T F G Q _ _ hq]
      exact (trackingHit_le_one T F G P _ _).trans
        (le_add_of_nonneg_left (trackingHit_nonneg T F _ P _ _))
    by_cases hG : G s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F G P _ _ hs hG]
      exact add_nonneg (trackingHit_nonneg T F _ P _ _) (trackingHit_nonneg T F _ Q _ _)
    have hG' : ¬G s := fun hh => hG (Or.inl hh)
    have hA : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F G P _ _ hs hG' hA,
      trackingHit_go T F _ P _ _ hs (by tauto) hA,
      trackingHit_go T F G Q _ _ hq hG' hA,←add_div,←Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _) (Nat.cast_nonneg _)

theorem trackingHit_or_split_new_guard (T : Finset Offer) (F : Finset Edge)
    (G P Q : TrackingState→Prop) (n : ℕ) (s : TrackingState) :
    trackingHit T F G (fun z => P z ∨ Q z) n s≤
      trackingHit T F (fun z => G z ∨ Q z) P n s+trackingHit T F G Q n s := by
  induction n generalizing s with
  | zero =>
    rw [trackingHit_zero,trackingHit_zero,trackingHit_zero]
    unfold trackingBit
    by_cases hp : P s <;> by_cases hq : Q s <;> simp [hp,hq]
  | succ n ih =>
    by_cases hs : P s
    · rw [trackingHit_now T F G (fun z => P z ∨ Q z) _ _ (Or.inl hs),trackingHit_now T F _ P _ _ hs]
      exact le_add_of_nonneg_right (trackingHit_nonneg T F G Q _ _)
    by_cases hq : Q s
    · rw [trackingHit_now T F G Q _ _ hq]
      exact (trackingHit_le_one T F G _ _ _).trans
        (le_add_of_nonneg_left (trackingHit_nonneg T F _ P _ _))
    by_cases hG : G s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F G (fun z => P z ∨ Q z) _ _ (by tauto) hG]
      exact add_nonneg (trackingHit_nonneg T F _ P _ _) (trackingHit_nonneg T F _ Q _ _)
    have hG' : ¬G s := fun hh => hG (Or.inl hh)
    have hA : (ordinaryChoices T s.graph F).Nonempty := by tauto
    rw [trackingHit_go T F G (fun z => P z ∨ Q z) _ _ (by tauto) hG' hA,
      trackingHit_go T F _ P _ _ hs (by tauto) hA,
      trackingHit_go T F G Q _ _ hq hG' hA,←add_div,←Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => ih _) (Nat.cast_nonneg _)

end JSP960.RemovalTerminalLaw
