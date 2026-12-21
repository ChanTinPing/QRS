module

public import TrueFourCycleEffectivePathMeeting
@[expose] public section

/-! The (k)-th term of the effective path expansion reads only
the first (k) factors and the first (k+1) spokes from the chosen
endpoint. The left and right terms are independent whenever these
two read intervals are disjoint; independence is not asserted for
the true dynamically shared priority tape. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators
noncomputable section

def effectivePathProbe : ℕ → List EffectivePathStep → ℝ → ℝ
  | 0, _, _ => 1
  | _+1, [], _ => 0
  | k+1, s::ls, cut => pathBoolWeight (s.eligible cut)*effectivePathProbe k ls s.mark

theorem weighted_path_get_eq_probe (ls : List EffectivePathStep) (cut : ℝ)
    (i : Fin (weightedPathProbeEntries ls cut).length) :
    (weightedPathProbeEntries ls cut).get i = effectivePathProbe i.val ls cut := by
  induction ls generalizing cut with
  | nil =>
      have hi : i.val = 0 := by
        have hh := i.isLt
        change i.val < 1 at hh
        omega
      have he : i = ⟨0,by simp [weightedPathProbeEntries]⟩ := Fin.ext hi
      rw [he]
      rfl
  | cons s ls ih =>
      by_cases h : i.val = 0
      · have he : i = ⟨0,by simp [weightedPathProbeEntries]⟩ := Fin.ext h
        rw [he]
        rfl
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
        have hlt : k < (weightedPathProbeEntries ls s.mark).length := by
          have hh := i.isLt
          simp only [weightedPathProbeEntries,List.length_cons,List.length_map,hk] at hh
          omega
        have he : i = ⟨k+1,by simpa [hk] using i.isLt⟩ := Fin.ext hk
        rw [he]
        change _ = pathBoolWeight (s.eligible cut)*effectivePathProbe k ls s.mark
        rw [← ih s.mark ⟨k,hlt⟩]
        change ((weightedPathProbeEntries ls s.mark).map (fun a => pathBoolWeight
          (s.eligible cut)*a)).get ⟨k,by simpa only [List.length_map] using hlt⟩ = _
        simp only [List.get_eq_getElem,List.getElem_map]

theorem effectivePathProbe_eq_of_first {k : ℕ} {ls rs : List EffectivePathStep} {s : ℝ}
    (h : ls.take k = rs.take k) : effectivePathProbe k ls s = effectivePathProbe k rs s := by
  induction k generalizing ls rs s with
  | zero => rfl
  | succ k ih =>
      cases ls with
      | nil =>
          cases rs with
          | nil => rfl
          | cons r rs => simp at h
      | cons l ls =>
          cases rs with
          | nil => simp at h
          | cons r rs =>
              have h' : l = r ∧ ls.take k = rs.take k := by simpa using h
              rw [h'.1]
              simp only [effectivePathProbe,ih h'.2]

/-- Different primitive tags are independent even when their path
positions coincide. Tags with the same kind and position alias. -/
abbrev EffectivePathKey := Fin 3 × ℕ

def effectiveLeftReadRange (k : ℕ) : Finset EffectivePathKey :=
  (({0} : Finset (Fin 3)) ×ˢ Finset.range (k+1)) ∪ ({1,2} ×ˢ Finset.range k)

def effectiveRightReadRange (L l : ℕ) : Finset EffectivePathKey :=
  (({0} : Finset (Fin 3)) ×ˢ Finset.Icc (L-l) L) ∪ ({1,2} ×ˢ Finset.Ico (L-l) L)

theorem effective_left_read_membership (i : EffectivePathKey) (k : ℕ) :
    i ∈ effectiveLeftReadRange k ↔
      (i.1 = 0 ∧ i.2 ≤ k) ∨ (i.1 ≠ 0 ∧ i.2 < k) := by
  rcases i with ⟨c,q⟩
  fin_cases c <;> simp [effectiveLeftReadRange,Nat.lt_succ_iff]

theorem effective_right_read_membership (i : EffectivePathKey) (L l : ℕ) :
    i ∈ effectiveRightReadRange L l ↔
      (i.1 = 0 ∧ L-l ≤ i.2 ∧ i.2 ≤ L) ∨ (i.1 ≠ 0 ∧ L-l ≤ i.2 ∧ i.2 < L) := by
  rcases i with ⟨c,q⟩
  fin_cases c <;> simp [effectiveRightReadRange,and_assoc]

theorem effective_path_reads_disjoint {L k l : ℕ} (h : k+l < L) :
    Disjoint (effectiveLeftReadRange k) (effectiveRightReadRange L l) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rw [effective_left_read_membership] at hi
  rw [effective_right_read_membership] at hj
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · omega
  · exact hj.1 hi.1
  · exact hi.1 hj.1
  · omega

theorem effective_path_reads_meet_single_spoke {L k l : ℕ} (h : k+l = L) :
    effectiveLeftReadRange k ∩ effectiveRightReadRange L l = {(0,k)} := by
  ext i
  simp only [Finset.mem_inter,effective_left_read_membership,effective_right_read_membership,
    Finset.mem_singleton,Prod.ext_iff]
  constructor
  · rintro ⟨hi,hj⟩
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact ⟨hi.1,by omega⟩
    · exact (hj.1 hi.1).elim
    · exact (hi.1 hj.1).elim
    · omega
  · rintro ⟨h0,hk⟩
    exact ⟨Or.inl ⟨h0,by omega⟩,Or.inl ⟨h0,by omega,by omega⟩⟩

/-- Both probes here are arbitrary real-valued readouts of their
respective coordinate sets. We integrate over the exact union of
coordinates; unused independent outside coordinates can be omitted. -/
theorem effective_path_disjoint_probe_product
    {L k l : ℕ} (h : k+l < L) (μ : EffectivePathKey → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (left : (effectiveLeftReadRange k → ℝ) → ℝ)
    (right : (effectiveRightReadRange L l → ℝ) → ℝ) :
    let s := effectiveLeftReadRange k
    let t := effectiveRightReadRange L l
    (∫ x : (s ∪ t : Finset EffectivePathKey) → ℝ,
      left (fun i : s => x ⟨i,Finset.mem_union_left t i.2⟩) *
        right (fun i : t => x ⟨i,Finset.mem_union_right s i.2⟩)
        ∂Measure.pi (fun i : (s ∪ t : Finset EffectivePathKey) => μ i.val)) =
      (∫ x : s → ℝ, left x ∂Measure.pi (fun i : s => μ i.val)) *
      (∫ y : t → ℝ, right y ∂Measure.pi (fun i : t => μ i.val)) := by
  intro s t
  have hd : Disjoint s t := effective_path_reads_disjoint h
  let e := MeasurableEquiv.piFinsetUnion (fun _ : EffectivePathKey => ℝ) hd
  have he := measurePreserving_piFinsetUnion hd μ
  have hl (z : (s → ℝ) × (t → ℝ)) (i : s) :
      e z ⟨i,Finset.mem_union_left t i.2⟩ = z.1 i := by
    change (Equiv.piCongrLeft (fun _ : (s ∪ t : Finset EffectivePathKey) => ℝ)
      (Equiv.Finset.union s t hd)) ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm z)
      (Equiv.Finset.union s t hd (Sum.inl i)) = _
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hr (z : (s → ℝ) × (t → ℝ)) (i : t) :
      e z ⟨i,Finset.mem_union_right s i.2⟩ = z.2 i := by
    change (Equiv.piCongrLeft (fun _ : (s ∪ t : Finset EffectivePathKey) => ℝ)
      (Equiv.Finset.union s t hd)) ((Equiv.sumPiEquivProdPi (fun _ => ℝ)).symm z)
      (Equiv.Finset.union s t hd (Sum.inr i)) = _
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  rw [← he.integral_comp e.measurableEmbedding]
  rw [← integral_prod_mul left right]
  apply integral_congr_ae
  filter_upwards [] with z
  change left (fun i => e z ⟨i,Finset.mem_union_left t i.2⟩)*
     right (fun i => e z ⟨i,Finset.mem_union_right s i.2⟩) = _
  rw [show (fun i : s => e z ⟨i,Finset.mem_union_left t i.2⟩) = z.1 from funext (hl z)]
  rw [show (fun i : t => e z ⟨i,Finset.mem_union_right s i.2⟩) = z.2 from funext (hr z)]

end
end JSP960.TrueFourCycle
