module

public import TrueFourCycleOffLastRankBudget
public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.RealRankBridge
open scoped ENNReal
noncomputable section

/-- Rare events constant on each full rank chamber cost at most one factor
m+1 under deterministic OFF=1. This includes the unused replica clocks;
the main paid-word measure never uses this bound. -/
theorem off_last_rare_transfer {J : Type*} [Fintype J] (m : ℕ)
    (hm : Fintype.card J=m) (Bad : Set (J⊕Unit→ℝ))
    (hInv : ∀ (q : Fin (m+1)≃(J⊕Unit)) x y,
      x∈PriorityClockLaw.chamber q → y∈PriorityClockLaw.chamber q →
      (∀ a,x a≤1) → (∀ a,y a≤1) → x∈Bad → y∈Bad) :
    PriorityClockLaw.clockMeasure clockMeasure (offClockOne ⁻¹' Bad) ≤
      (m+1:ℝ≥0∞)*PriorityClockLaw.clockMeasure clockMeasure Bad := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let S : Finset (Fin m≃J) := Finset.univ.filter fun e =>
    ∃ x : J→ℝ,x∈PriorityClockLaw.chamber e ∧ (∀ a,x a<1) ∧ offClockOne x∈Bad
  have hFree : (offClockOne ⁻¹' Bad) ≤ᵐ[PriorityClockLaw.clockMeasure clockMeasure]
      (offClockOne ⁻¹' PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))) := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=J) clockMeasure,
      iid_clocks_below_one (I:=J)] with x hI hU
    intro hx
    obtain ⟨e,he⟩ := PriorityClockLaw.exists_chamber hI
    let e' : Fin m≃J := (finCongr hm.symm).trans e
    have he' : x∈PriorityClockLaw.chamber e' := by
      change StrictMono (x ∘ e')
      intro a b hab
      exact he (show (finCongr hm.symm a)<(finCongr hm.symm b) from hab)
    have hS : e'∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,he',hU,hx⟩
    change offClockOne x∈PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))
    simp only [PriorityClockLaw.rankingEvent,Set.mem_iUnion]
    refine ⟨⟨appendOffPivotLast m e',Finset.mem_map_of_mem (appendOffPivotLast m) hS⟩,?_⟩
    exact (off_one_chamber_equiv x hU e').2 he'
  have hFull : PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))
      ≤ᵐ[PriorityClockLaw.clockMeasure clockMeasure] Bad := by
    filter_upwards [iid_clocks_below_one (I:=J⊕Unit)] with z hz
    intro hz'
    change z∈PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m)) at hz'
    simp only [PriorityClockLaw.rankingEvent,Set.mem_iUnion] at hz'
    obtain ⟨⟨e,he⟩,hZ⟩ := hz'
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x,hX,hU,hB⟩ := (Finset.mem_filter.mp hQ).2
    have hx1 (a : J⊕Unit) : offClockOne x a≤1 := by
      cases a with
      | inl u => exact (hU u).le
      | inr u => exact le_rfl
    exact hInv _ _ z ((off_one_chamber_equiv x hU q).2 hX) hZ hx1 (fun a=>(hz a).le) hB
  calc
    _ ≤ _ := measure_mono_ae hFree
    _ = _ := fixed_off_one_rank_event_mass S
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_right (measure_mono_ae hFull) _

end
end JSP960.TrueFourCycle
