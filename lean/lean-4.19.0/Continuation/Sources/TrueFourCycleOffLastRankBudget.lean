module

public import TrueFourCycleAppendOffPivotLast
public import BookSingleSurvivalRealRankBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.RealRankBridge
open scoped ENNReal
noncomputable section

def offClockOne {J : Type*} (x : J→ℝ) : J⊕Unit→ℝ := Sum.elim x (fun _=>1)

theorem off_one_chamber_equiv {J : Type*} {m : ℕ} (x : J→ℝ) (hx : ∀ a,x a<1) (e : Fin m≃J) :
      offClockOne x∈PriorityClockLaw.chamber (appendOffPivotLast m e) ↔
        x∈PriorityClockLaw.chamber e := by
  change StrictMono (offClockOne x ∘ appendOffPivotLast m e) ↔ StrictMono (x ∘ e)
  constructor
  · intro h i j hij
    have hh := h (show i.castSucc<j.castSucc from hij)
    simpa [Function.comp_def,offClockOne] using hh
  · intro h i j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · refine Fin.lastCases ?_ (fun i=>?_) i
      · intro hij
        exact (lt_irrefl _ hij).elim
      · intro _
        simpa [Function.comp_def,offClockOne] using hx (e i)
    · refine Fin.lastCases ?_ (fun i=>?_) i
      · intro hij
        exact (not_lt_of_ge (Fin.le_last _) hij).elim
      · intro hij
        simpa [Function.comp_def,offClockOne] using h (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Rank-based overflow or depth failure under deterministic OFF=1 is
exactly the corresponding ordinary full-coordinate ranking event, times
the number of full coordinates. All unused replicas are included. -/
theorem fixed_off_one_rank_event_mass
    {J : Type*} [Fintype J] {m : ℕ} (S : Finset (Fin m ≃ J)) :
    PriorityClockLaw.clockMeasure clockMeasure
      (offClockOne ⁻¹' PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))) =
      PriorityClockLaw.clockMeasure clockMeasure
        (PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))) * (m+1:ℝ≥0∞) := by
  classical
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hEq : (offClockOne ⁻¹' PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m)))
      =ᵐ[PriorityClockLaw.clockMeasure clockMeasure] PriorityClockLaw.rankingEvent S := by
    filter_upwards [iid_clocks_below_one (I:=J)] with x hx
    apply propext
    change offClockOne x∈PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m)) ↔
      x∈PriorityClockLaw.rankingEvent S
    simp only [PriorityClockLaw.rankingEvent,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨q,hq⟩,hC⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hq
      exact ⟨⟨e,he⟩,(off_one_chamber_equiv x hx e).mp hC⟩
    · rintro ⟨⟨e,he⟩,hC⟩
      exact ⟨⟨appendOffPivotLast m e,Finset.mem_map_of_mem (appendOffPivotLast m) he⟩,(off_one_chamber_equiv x hx e).mpr hC⟩
  rw [measure_congr hEq,append_off_pivot_last_ranking_mass,Nat.cast_add,Nat.cast_one]
  have h₀ : (m+1:ℝ≥0∞)≠0 := by simp
  have hTop : (m+1:ℝ≥0∞)≠⊤ := by simp
  rw [mul_assoc,ENNReal.inv_mul_cancel h₀ hTop,mul_one]

end
end JSP960.TrueFourCycle
