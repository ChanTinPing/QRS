module

public import TerminalDegreeGridRankLaw
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample MeasureTheory
open scoped ENNReal
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem degree_probability_split (P : FiniteLaw E) (A B : E→Prop) :
    probability P A=probability P (fun x=>A x ∧ B x)+
      probability P (fun x=>A x ∧ ¬B x) := by
  classical
  unfold probability
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA,hB]

omit [DecidableEq E] in
theorem degree_probability_nonneg (P : FiniteLaw E) (A : E→Prop) :
    0≤probability P A := by
  classical
  unfold probability
  exact sum_nonneg (fun _ _=>ite_nonneg (P.nonneg _) le_rfl)

omit [DecidableEq E] in
theorem degree_probability_at_most_one (P : FiniteLaw E) (A : E→Prop) :
    probability P A≤1 :=
  (probability_mono P A (fun _=>True) (by simp)).trans (by simp [probability_const])

/-- If a physical statistic only depends on clock comparisons off ties,
the grid-to-uniform-ranking error is independent of the number of
different realized exploration transcripts. -/
theorem grid_event_to_uniform_rank (m : ℕ) (A : (E→Fin (m+1))→Prop) (B : GridRank E→Prop)
    (h : ∀ x e, gridChamber e x→(A x↔B e)) :
    |probability (gridLaw m) A-probability (uniformFinite (GridRank E)) B|≤
      (Fintype.card E:ℝ)^2/(m+1:ℝ) := by
  let P := gridLaw (E:=E) m
  let a := probability P (fun x=>¬Function.Injective x)
  let b := probability (uniformFinite (GridRank E)) B
  let t := probability P (fun x=>A x ∧ ¬Function.Injective x)
  have hGood := grid_rank_fibre_uniform_scaled m B
  have hEq : (fun x=>A x ∧ Function.Injective x)=(fun x=>∃ e,gridChamber e x ∧ B e) := by
    funext x
    apply propext
    constructor
    · rintro ⟨hA,hi⟩
      obtain ⟨e,he⟩:=(grid_chamber_iff_exists x).mpr hi
      exact ⟨e,he,(h x e he).mp hA⟩
    · rintro ⟨e,he,hB⟩
      exact ⟨(h x e he).mpr hB,(grid_chamber_iff_exists x).mp ⟨e,he⟩⟩
  have hs := degree_probability_split P A Function.Injective
  rw [hEq,hGood] at hs
  have hc := degree_probability_split P (fun _=>True) Function.Injective
  simp only [true_and,probability_const,ite_true] at hc
  have hbt : 0≤b := degree_probability_nonneg _ _
  have hb1 : b≤1 := degree_probability_at_most_one _ _
  have hat : 0≤a := degree_probability_nonneg _ _
  have htt : 0≤t := degree_probability_nonneg _ _
  have hta : t≤a := probability_mono P _ _ (fun _ he=>he.2)
  change |probability P A-b|≤_
  have hh : probability P A-b=t-a*b := by
    change probability P A=probability P Function.Injective*b+t at hs
    change 1=probability P Function.Injective+a at hc
    linarith [congrArg (fun x : ℝ=>x*b) hc]
  rw [hh,abs_le]
  have hab := mul_nonneg hat hbt
  have hab' : a*b≤a := mul_le_of_le_one_right hat hb1
  have hTie : a≤(Fintype.card E:ℝ)^2/(m+1:ℝ) := grid_probability_any_tie m
  exact ⟨by linarith,by linarith⟩

theorem uniform_rank_probability_eq_clock_chambers
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (B : GridRank E→Prop) [DecidablePred B] :
    probability (uniformFinite (GridRank E)) B =
      (JSP960.PriorityClockLaw.clockMeasure μ
        (JSP960.PriorityClockLaw.rankingEvent (univ.filter B))).toReal := by
  classical
  rw [JSP960.PriorityClockLaw.measure_rankingEvent]
  unfold probability
  simp only [uniformFinite,←sum_filter,sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,one_div]
  let e := (Fintype.equivFin E).symm
  let F := Equiv.equivCongr (Equiv.refl (Fin (Fintype.card E))) e.symm
  rw [Fintype.card_congr F,Fintype.card_perm,Fintype.card_fin]

#print axioms grid_event_to_uniform_rank
#print axioms uniform_rank_probability_eq_clock_chambers
end
end JSP960.TerminalDegreeAdaptive
