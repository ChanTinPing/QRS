module

public import TrueFourCycleNativeInitialCorePivotPorts
public import TrueFourCycleNativeDecodedMarkedAnneal
@[expose] public section

/-! Anneal an initial defect without conditioning its host
probability on positive continuations. A deterministic catalogue
roster is allowed to depend on the fixed accepted-prefix graph;
the host-only required template must be named before averaging.
Each chart may account for at most its one decoded shared pivot. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open MeasureTheory Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 3100000 in
theorem initial_host_only_marked_roster_anneal
    {H I J W : Type*} [Fintype I] [Fintype J] [DecidableEq W]
    {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (P : OutcomeLaw H) (μ : (h : H)→Measure (X h)) (hμ : ∀ h,IsFiniteMeasure (μ h))
    (event : I→(h : H)→Set (X h)) (ok : J→H→Bool)
    (roster : J→H→Finset W) (covers : J→(h : H)→W→Set (X h))
    (mark : J→H→W→Option I) (Q : J→ℝ) (price : J→ℝ)
    (hPrice : ∀ j,0≤price j)
    (hCount : ∀ j h,h∈P.outcomes → ((roster j h).card:ℝ)≤Q j)
    (hCover : ∀ i h,h∈P.outcomes → ∀ x∈event i h,∃ j,∃ w,
      w∈roster j h ∧ mark j h w=some i ∧ x∈covers j h w)
    (hOk : ∀ j h w,∀ x∈covers j h w,ok j h=true)
    (hPay : ∀ j h,h∈P.outcomes → ok j h=true →
      ∀ w∈roster j h,(μ h (covers j h w)).toReal≤price j) :
    (∑ i,mixedClockMass P μ (event i))≤∑ j,prob P (ok j)*(Q j*price j) := by
  classical
  let S (j : J) (h : H) := roster j h
  let T (i : I) (j : J) (h : H) := (S j h).filter (fun w=>mark j h w=some i)
  have hOne (h : H) (hh : h∈P.outcomes) (i : I) :
      (μ h (event i h)).toReal≤∑ j,∑ w∈T i j h,(μ h (covers j h w)).toReal := by
    letI : IsFiniteMeasure (μ h) := hμ h
    have hC : event i h⊆⋃ j,⋃ w∈T i j h,covers j h w := by
      intro x hx
      obtain ⟨j,w,hw,hm,hx'⟩ := hCover i h hh x hx
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hw,hm⟩,hx'⟩⟩⟩
    exact ((measureReal_mono hC).trans (measureReal_iUnion_fintype_le _)).trans
      (Finset.sum_le_sum (fun j _=>measureReal_biUnion_finset_le _ _))
  have hPriceConditional (h : H) (hh : h∈P.outcomes) (j : J) :
      (∑ i,∑ w∈T i j h,(μ h (covers j h w)).toReal)≤bit (ok j h)*(Q j*price j) := by
    have hSum : (∑ i,∑ w∈T i j h,(μ h (covers j h w)).toReal)≤
        ∑ w∈S j h,(μ h (covers j h w)).toReal := by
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
    · have hx (w : W) : covers j h w=∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro x hx
        simpa [hc] using hOk j h w x hx
      simp [hx,bit,hc]
    · simp only [bit,hc,if_true,one_mul]
      calc
        _ ≤ ∑ _∈S j h,price j := Finset.sum_le_sum (fun _ hw=>hPay j h hh hc _ hw)
        _ = ((S j h).card:ℝ)*price j := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hCount j h hh) (hPrice j)
  unfold mixedClockMass prob
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  calc
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ i,∑ j,∑ w∈T i j h,(μ h (covers j h w)).toReal := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hOne h hh i)) (P.weight_nonneg h hh)
    _ ≤ ∑ h∈P.outcomes,P.weight h*∑ j,bit (ok j h)*(Q j*price j) := by
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg h hh)
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _=>hPriceConditional h hh j)
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm

end
end JSP960.TrueFourCycle

