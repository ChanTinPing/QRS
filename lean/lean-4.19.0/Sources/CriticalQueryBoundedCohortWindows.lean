module

public import CriticalQueryActualCohortPropagation
@[expose] public section

/-!
# Real cohort inheritance needs score control only up to one cohort width
This makes the gain over a full-prefix martingale bound explicit. Every
parent subinterval in the archive has length at most W, not K.
-/
namespace JSP960.CriticalQuery.FIFO
open Finset
noncomputable section
variable {V : Type*}

theorem archived_group_length_le (seed : List V) (hist : List (CohortBatches V))
    (hCo : coherentCohorts seed hist) (W : ℝ)
    (hW : ∀ t ≤ hist.length,((cohortFull seed (hist.drop t)).length:ℝ)≤W)
    (grp : CohortBatches V) (hGrp : grp∈hist) : (grp.length:ℝ)≤W := by
  induction hist with
  | nil => simp at hGrp
  | cons g gs ih =>
    obtain ⟨h1,h2⟩ := hCo
    rcases List.mem_cons.mp hGrp with rfl|hh
    · have he : (parentList grp).length=grp.length := by simp [parentList]
      rw [←he,h1]
      exact hW 1 (by simp)
    · apply ih h2 _ hh
      intro t ht
      exact hW (t+1) (by simp; exact ht)

theorem real_cohort_group_length_le {Q : Queue V} (C : CohortBook Q) (W : ℝ)
    (hW : ∀ t ≤ C.history.length,((cohortFull C.seed (C.history.drop t)).length:ℝ)≤W)
    (grp : CohortBatches V) (hGrp : grp=C.scanned ∨ grp∈C.history) : (grp.length:ℝ)≤W := by
  rcases hGrp with rfl|hh
  · have h := hW 0 (Nat.zero_le _)
    simp only [List.drop_zero,←C.current_full,List.length_append,parentList,List.length_map,Nat.cast_add] at h
    linarith [show 0≤(Q.current.length:ℝ) by positivity]
  · exact archived_group_length_le C.seed C.history C.coherent W hW _ hh

theorem actual_deep_cohorts_prefix_on_width (Q : Queue V) (C : CohortBook Q)
    (tape : List (Option (V×List V))) (hTape : componentBatches C=trailingPops [] tape)
    (s L : ℕ) (hs : s+1≤C.history.length) (test : ℕ→V→ℝ)
    (b ε R W : ℝ) (hb : 0≤b) (hR : 0≤R)
    (hB : ∀ i < s+1,∀ z,|test i z|≤b)
    (hTail : ∀ z, |test (s+1) z|≤R)
    (hSize : ∀ grp,(grp=C.scanned ∨ grp∈C.history)→∀ elem∈grp,elem.2.length≤L)
    (hWidth : ∀ t ≤ C.history.length,((cohortFull C.seed (C.history.drop t)).length:ℝ)≤W)
    (hScore : ∀ i < s+1,∀ done before after,
       (done.length:ℝ)≤W → tape=before++done.map some++after→
       |weight (test i) (childList done)-weight (test (i+1)) (parentList done)|≤ε) :
    (∀ k,|weight (test 0) ((cohortFull C.seed C.history).take k)|≤(s+1)*(ε+L*b)+W*R) ∧
    (∀ k,|weight (test 0) (Q.next.take k)|≤(s+1)*(ε+L*b)+W*R) := by
  have hDrive (i : ℕ) (hi : i<s+1) (grp : CohortBatches V) (hg : grp=C.scanned ∨ grp∈C.history)
      (done rest : CohortBatches V) (hp : grp=done++rest) :
      |weight (test i) (childList done)-weight (test (i+1)) (parentList done)|≤ε := by
    obtain ⟨prior,later,he⟩ := component_prefix_is_tape_interval C tape hTape grp done rest hg hp
    have hLen : (done.length:ℝ)≤(grp.length:ℝ) := by
      rw [hp,List.length_append]
      exact_mod_cast Nat.le_add_right done.length rest.length
    exact hScore i hi done prior later (hLen.trans (real_cohort_group_length_le C W hWidth grp hg)) he
  have absorb (j k : ℕ) (hk : j≤C.history.length) :
      |weight (test (s+1)) ((cohortFull C.seed (C.history.drop j)).take k)|≤W*R := by
    let T := cohortFull C.seed (C.history.drop j)
    have hh : ((T.take k).length:ℝ)≤(T.length:ℝ) := by exact_mod_cast (show (T.take k).length≤T.length by rw [List.length_take]; exact min_le_right _ _)
    exact (weight_abs_le _ _ R (fun z _=>hTail z)).trans
      (mul_le_mul_of_nonneg_right (hh.trans (hWidth j hk)) hR)
  refine ⟨?_,?_⟩
  · intro k
    obtain ⟨a,ha⟩ := archive_prefix_propagates C.seed C.history C.coherent
      (s+1) 0 k L hs test b ε hb
      (by simpa using hB) (fun grp hg=>hSize grp (Or.inr hg))
      (fun i hi grp hg=>hDrive i (by simpa using hi) grp (Or.inr hg))
    simp only [zero_add] at ha
    have hh := abs_sub_le (weight (test 0) ((cohortFull C.seed C.history).take k))
      (weight (test (s+1)) ((cohortFull C.seed (C.history.drop (s+1))).take a)) 0
    simp only [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (add_le_add (by simpa only [Nat.cast_add,Nat.cast_one] using ha)
      (absorb (s+1) a hs))
  · intro k
    obtain ⟨a,ha⟩ := one_cohort_step (cohortFull C.seed C.history) C.scanned k L (test 0) (test 1)
      b ε ⟨Q.current,C.current_full.symm⟩ (hSize _ (Or.inl rfl)) hb
      (fun z _=>hB 0 (by omega) z) (hDrive 0 (by omega) _ (Or.inl rfl))
    obtain ⟨a',ha'⟩ := archive_prefix_propagates C.seed C.history C.coherent s 1 a L
      (by omega) test b ε hb (fun i hi=>hB i (by omega))
      (fun grp hg=>hSize grp (Or.inr hg))
      (fun i hi grp hg=>hDrive i (by omega) grp (Or.inr hg))
    have h1 : (1+s)=(s+1) := by omega
    rw [h1] at ha'
    rw [C.next_full]
    have hT := abs_sub_le (weight (test 0) ((childList C.scanned).take k))
      (weight (test 1) ((cohortFull C.seed C.history).take a))
      (weight (test (s+1)) ((cohortFull C.seed (C.history.drop s)).take a'))
    have h0 := abs_sub_le (weight (test 0) ((childList C.scanned).take k))
      (weight (test (s+1)) ((cohortFull C.seed (C.history.drop s)).take a')) 0
    simp only [sub_zero,zero_sub,abs_neg] at h0
    exact h0.trans ((add_le_add (hT.trans (add_le_add ha ha')) (absorb s a' (by omega))).trans_eq
      (by ring))


#print axioms actual_deep_cohorts_prefix_on_width
end
end JSP960.CriticalQuery.FIFO
