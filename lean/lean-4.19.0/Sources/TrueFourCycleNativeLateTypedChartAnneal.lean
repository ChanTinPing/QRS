module

public import TrueFourCycleNativeLateDecodedPrefixSpread
@[expose] public section

/-! The pending pivot here is a scoped occurrence of the actual
handoff host. Its finite type therefore depends on the prefix.
The local union over pivots commutes with the fixed-chart
annealing without embedding either marks or words into any ambient
catalogue. Here the word family itself can be selected from the
actual host's typed trimmed catalogue. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.AnnealFixed
open MeasureTheory Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem dependent_marked_prefix_finite_chart_mass
    {H J : Type*} [Fintype J]
    {I A X : H→Type*} [∀ h,Fintype (I h)] [∀ h,DecidableEq (A h)] [∀ h,MeasurableSpace (X h)]
    (P : OutcomeLaw H) (clock : (h : H)→Measure (X h))
    (hFinite : ∀ h,IsFiniteMeasure (clock h))
    (event : (h : H)→I h→Set (X h)) (ok : J→H→Bool)
    (S : J→(h : H)→Finset (A h)) (count : J→ℕ) (hRows : ∀ j h,(S j h).card≤count j)
    (covers : J→(h : H)→A h→Set (X h)) (mark : J→(h : H)→A h→Option (I h))
    (price : J→ℝ) (hPrice : ∀ j,0≤price j)
    (hCover : ∀ h,h∈P.outcomes→∀ i,∀ x∈event h i,∃ j,∃ w,
      w∈S j h ∧ mark j h w=some i ∧ x∈covers j h w)
    (hSupport : ∀ j h w,∀ x∈covers j h w,ok j h=true)
    (hMass : ∀ j h,h∈P.outcomes → ok j h=true→
      ∀ w∈S j h,(clock h (covers j h w)).toReal≤price j) :
    (∑ h∈P.outcomes,P.weight h*(∑ i : I h,(clock h (event h i)).toReal))≤
       ∑ j,prob P (ok j)*((count j:ℝ)*price j) := by
  classical
  let T (h : H) (i : I h) (j : J) := (S j h).filter (fun w=>mark j h w=some i)
  have hOne (h : H) (hh : h∈P.outcomes) (i : I h) :
      (clock h (event h i)).toReal≤∑ j,∑ w∈T h i j,(clock h (covers j h w)).toReal := by
    letI : IsFiniteMeasure (clock h) := hFinite h
    have hC : event h i⊆⋃ j,⋃ w∈T h i j,covers j h w := by
      intro x hx
      obtain ⟨j,w,hw,hm,hx'⟩ := hCover h hh i x hx
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hw,hm⟩,hx'⟩⟩⟩
    exact ((measureReal_mono hC).trans (measureReal_iUnion_fintype_le _)).trans
      (Finset.sum_le_sum (fun j _=>measureReal_biUnion_finset_le _ _))
  have hCount (h : H) (hh : h∈P.outcomes) (j : J) :
      (∑ i : I h,∑ w∈T h i j,(clock h (covers j h w)).toReal) ≤
        bit (ok j h)*((count j:ℝ)*price j) := by
    have hSum : (∑ i : I h,∑ w∈T h i j,(clock h (covers j h w)).toReal) ≤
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
    · have hx (w : A h) : covers j h w=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        simpa [hc] using hSupport j h w x hx
      simp [hx,bit,hc]
    · simp only [bit,hc,if_true,one_mul]
      calc
        _ ≤ ∑ _∈S j h,price j := Finset.sum_le_sum (fun _ hw=>hMass j h hh hc _ hw)
        _ = ((S j h).card:ℝ)*price j := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast hRows j h)
          (hPrice j)
  calc
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ i : I h,∑ j,∑ w∈T h i j,(clock h (covers j h w)).toReal := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hOne h hh i)) (P.weight_nonneg h hh)
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ j,bit (ok j h)*((count j:ℝ)*price j) := by
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg h hh)
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _=>hCount h hh j)
    _ = _ := by
      unfold prob
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm

end
end JSP960.TrueFourCycle
