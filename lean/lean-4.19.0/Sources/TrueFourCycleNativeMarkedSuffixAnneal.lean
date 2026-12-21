module

public import TrueFourCycleAbstractSuffixChoices
public import TrueFourCycleMarkedAnneal
@[expose] public section

/-! The active pivot of a bad effective term can occur in the
unregistered suffix, so it need not be identified by the fixed
physical spread code alone. Each full suffix word identifies it
uniquely. Sum over marks *after* decoding that word but before
estimating the number of noncore choices. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open MeasureTheory Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 2100000 in
theorem mixed_marked_prefix_and_abstract_suffix_mass
    {H I J A : Type*} [Fintype I] [Fintype J] [DecidableEq A]
    {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (P : OutcomeLaw H) (clock : (h : H)→Measure (X h))
    (hFinite : ∀ h,IsFiniteMeasure (clock h))
    (event : I→(h : H)→Set (X h)) (ok : J→H→Bool)
    (schedule : J→List (Option A)) (pre : J→List A)
    (rows : J→H→List A→Finset A) (B : ℕ) (hRows : ∀ j h p,(rows j h p).card≤B)
    (covers : J→(h : H)→List A→Set (X h)) (mark : J→H→List A→Option I)
    (price : J→ℝ) (hPrice : ∀ j,0≤price j)
    (hCover : ∀ i h,h∈P.outcomes→∀ x∈event i h,∃ j,∃ w,
      w∈suffixWords (rows j h) (pre j) (schedule j) ∧ mark j h w=some i ∧ x∈covers j h w)
    (hSupport : ∀ j h w,∀ x∈covers j h w,ok j h=true)
    (hMass : ∀ j h,h∈P.outcomes → ok j h=true→
      ∀ w∈suffixWords (rows j h) (pre j) (schedule j),(clock h (covers j h w)).toReal≤price j) :
    (∑ i,mixedClockMass P clock (event i))≤
       ∑ j,prob P (ok j)*((B:ℝ)^abstractSlotCount (schedule j)*price j) := by
  classical
  let S (j : J) (h : H) := suffixWords (rows j h) (pre j) (schedule j)
  let T (i : I) (j : J) (h : H) := (S j h).filter (fun w=>mark j h w=some i)
  have hOne (h : H) (hh : h∈P.outcomes) (i : I) :
      (clock h (event i h)).toReal≤∑ j,∑ w∈T i j h,(clock h (covers j h w)).toReal := by
    letI : IsFiniteMeasure (clock h) := hFinite h
    have hC : event i h⊆⋃ j,⋃ w∈T i j h,covers j h w := by
      intro x hx
      obtain ⟨j,w,hw,hm,hx'⟩ := hCover i h hh x hx
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hw,hm⟩,hx'⟩⟩⟩
    exact ((measureReal_mono hC).trans (measureReal_iUnion_fintype_le _)).trans
      (Finset.sum_le_sum (fun j _=>measureReal_biUnion_finset_le _ _))
  have hCount (h : H) (hh : h∈P.outcomes) (j : J) :
      (∑ i,∑ w∈T i j h,(clock h (covers j h w)).toReal) ≤
        bit (ok j h)*((B:ℝ)^abstractSlotCount (schedule j)*price j) := by
    have hSum : (∑ i,∑ w∈T i j h,(clock h (covers j h w)).toReal) ≤
        ∑ w∈S j h,(clock h (covers j h w)).toReal := by
      simp only [T,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro w _
      cases hM : mark j h w with
      | none => simp [hM]
      | some i =>
        rw [Finset.sum_eq_single i]
        · simp [hM]
        · intro i' _ hNe
          simp [hM,Ne.symm hNe]
        · simp
    apply hSum.trans
    cases hc : ok j h
    · have hx (w : List A) : covers j h w=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        simpa [hc] using hSupport j h w x hx
      simp [hx,bit,hc]
    · simp only [bit,hc,if_true,one_mul]
      calc
        _ ≤ ∑ _∈S j h,price j := Finset.sum_le_sum (fun _ hw=>hMass j h hh hc _ hw)
        _ = ((S j h).card:ℝ)*price j := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast suffixWords_card_le (rows j h) B (hRows j h) (pre j) (schedule j))
          (hPrice j)
  unfold mixedClockMass prob
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  calc
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ i,∑ j,∑ w∈T i j h,(clock h (covers j h w)).toReal := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hOne h hh i)) (P.weight_nonneg h hh)
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ j,bit (ok j h)*((B:ℝ)^abstractSlotCount (schedule j)*price j) := by
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg h hh)
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _=>hCount h hh j)
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm

end
end JSP960.TrueFourCycle

