module

public import CriticalQueryActualCohortIntervals
public import CriticalQueryActualHostBins
@[expose] public section

/-!
# Actual full-generation ancestry supplies finite signed propagation
Only this finite deterministic linking is needed after obtaining the
actual field-score bounds on real tape intervals. The archived cohorts
are never posited as independent lists.
-/
namespace JSP960.CriticalQuery.FIFO
open Finset
noncomputable section
variable {V : Type*}

theorem archive_prefix_propagates (seed : List V) (hist : List (CohortBatches V))
    (hCo : coherentCohorts seed hist) (s j l L : ℕ) (hs : s≤hist.length)
    (test : ℕ→V→ℝ) (b ε : ℝ) (hb : 0≤b)
    (hB : ∀ i < j+s,∀ z,|test i z|≤b)
    (hL : ∀ grp∈hist,∀ elem∈grp,elem.2.length≤L)
    (hDrive : ∀ i < j+s,∀ grp∈hist,∀ done rest,grp=done++rest→
       |weight (test i) (childList done)-weight (test (i+1)) (parentList done)|≤ε) :
    ∃ a, |weight (test j) ((cohortFull seed hist).take l)-
      weight (test (j+s)) ((cohortFull seed (hist.drop s)).take a)|≤ s*(ε+L*b) := by
  induction s generalizing hist j l with
  | zero => exact ⟨l,by simp⟩
  | succ s ih =>
    cases hist with
    | nil => simp at hs
    | cons grp prev =>
      obtain ⟨hc1,hc2⟩ := hCo
      obtain ⟨a,ha⟩ := one_cohort_step (cohortFull seed prev) grp l L (test j) (test (j+1))
        b ε ⟨[],by simp [hc1]⟩ (hL _ (by simp)) hb
        (fun z _=>hB j (by omega) z)
        (fun d r hdr=>hDrive j (by omega) grp (by simp) d r hdr)
      obtain ⟨a',ha'⟩ := ih prev hc2 (j+1) a (by simpa using hs)
        (fun i hi z=>hB i (by omega) z) (fun g hg=>hL g (List.mem_cons_of_mem _ hg))
        (fun i hi g hg=>hDrive i (by omega) g (List.mem_cons_of_mem _ hg))
      refine ⟨a',?_⟩
      have he : j+1+s=j+(s+1) := by omega
      rw [he] at ha'
      change |weight (test j) ((childList grp).take l)-
        weight (test (j+(s+1))) ((cohortFull seed (prev.drop s)).take a')|≤_
      have hh := abs_sub_le (weight (test j) ((childList grp).take l))
        (weight (test (j+1)) ((cohortFull seed prev).take a))
        (weight (test (j+(s+1))) ((cohortFull seed (prev.drop s)).take a'))
      exact hh.trans ((add_le_add ha ha').trans_eq (by push_cast; ring))

theorem actual_deep_cohorts_prefix (Q : Queue V) (C : CohortBook Q)
    (tape : List (Option (V×List V))) (hTape : componentBatches C=trailingPops [] tape)
    (s L : ℕ) (hs : s+1≤C.history.length) (test : ℕ→V→ℝ)
    (b ε R W : ℝ) (hb : 0≤b) (hR : 0≤R)
    (hB : ∀ i < s+1,∀ z,|test i z|≤b)
    (hTail : ∀ z, |test (s+1) z|≤R)
    (hSize : ∀ grp,(grp=C.scanned ∨ grp∈C.history)→∀ elem∈grp,elem.2.length≤L)
    (hWidth : ∀ t ≤ C.history.length,((cohortFull C.seed (C.history.drop t)).length:ℝ)≤W)
    (hScore : ∀ i < s+1,∀ done before after,
       tape=before++done.map some++after→
       |weight (test i) (childList done)-weight (test (i+1)) (parentList done)|≤ε) :
    (∀ k,|weight (test 0) ((cohortFull C.seed C.history).take k)|≤(s+1)*(ε+L*b)+W*R) ∧
    (∀ k,|weight (test 0) (Q.next.take k)|≤(s+1)*(ε+L*b)+W*R) := by
  have hDrive (i : ℕ) (hi : i<s+1) (grp : CohortBatches V) (hg : grp=C.scanned ∨ grp∈C.history)
      (done rest : CohortBatches V) (hp : grp=done++rest) :
      |weight (test i) (childList done)-weight (test (i+1)) (parentList done)|≤ε := by
    obtain ⟨prior,later,he⟩ := component_prefix_is_tape_interval C tape hTape grp done rest hg hp
    exact hScore i hi done prior later he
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

#print axioms actual_deep_cohorts_prefix
end
end JSP960.CriticalQuery.FIFO
