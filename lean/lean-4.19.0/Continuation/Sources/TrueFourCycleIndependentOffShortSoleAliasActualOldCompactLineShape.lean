module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSeedLiveCode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_short_old_snoc_of_last (A : List ℕ) (y : ℕ)
    (hy : A.getLast?=some y) : ∃ P,A=P++[y] := by
  induction A using List.reverseRecOn with
  | nil => simp at hy
  | append_singleton P v ih =>
    have hv : v=y := by simpa using hy
    exact ⟨P,by rw [hv]⟩

/-- The literal joined rim ends at the right start, also when
the right arm is empty. Its real starting position stays first. -/
theorem off_short_old_joined_ends
    (s t y : ℕ) (L R : List ℕ)
    (hL : (s::L).getLast?=some y) (hR : (t::R).getLast?=some y) :
    ∃ K,offShortAliasJoinedRim (s::L) (t::R)=s::K ∧
      (s::K).getLast?=some t ∧ K.length=L.length+R.length := by
  refine ⟨L++(t::R).reverse.drop 1,rfl,?_,?_⟩
  · cases R with
    | nil =>
      have hy : t=y := by simpa using hR
      simpa [hy] using hL
    | cons a R =>
      have hh : (a::R).getLast?=some y := by simpa using hR
      obtain ⟨P,hP⟩ := off_short_old_snoc_of_last (a::R) y hh
      have hRev : (t::a::R).reverse.drop 1=P.reverse++[t] := by
        calc
          _ = (t::(P++[y])).reverse.drop 1 := by rw [←hP]
          _ = _ := by simp [List.reverse_append,List.append_assoc,List.cons_append]
      rw [hRev,←List.append_assoc,←List.cons_append,List.getLast?_append_cons]
      simp
  · simp

/-- Fixed distinct-exit layout: no extra label is introduced for the
meeting y; the shape and its exact size come from the native arms. -/
theorem off_short_old_actual_distinct_compact_line
    (s t y : ℕ) (L R : List ℕ)
    (hL : (s::L).getLast?=some y) (hR : (t::R).getLast?=some y)
    (hLong : 2≤L.length+R.length) :
    ∃ M,offShortAliasJoinedRim (s::L) (t::R)=s::M++[t] ∧
      0<M.length ∧ (s::M++[t]).length=1+L.length+R.length := by
  obtain ⟨K,hK,hLast,hLen⟩ := off_short_old_joined_ends s t y L R hL hR
  cases K with
  | nil => simp at hLen; omega
  | cons a K =>
    have hh : (a::K).getLast?=some t := by simpa using hLast
    obtain ⟨M,hM⟩ := off_short_old_snoc_of_last (a::K) t hh
    rw [hM] at hK hLen
    simp only [List.length_append,List.length_singleton,List.length_nil] at hLen
    refine ⟨M,hK,by omega,?_⟩
    simp only [List.cons_append,List.length_cons,List.length_append,List.length_singleton,List.length_nil]
    omega

/-- Shared-exit layout removes the repeated closing start and
stores the genuine extra σ vertex instead. At least three
positive steps ensure the remaining rim is genuinely simple-size. -/
theorem off_short_old_actual_shared_compact_line
    (s y : ℕ) (L R : List ℕ)
    (hL : (s::L).getLast?=some y) (hR : (s::R).getLast?=some y)
    (hLong : 3≤L.length+R.length) :
    ∃ (t : ℕ) (M : List ℕ),
      offShortAliasJoinedRim (s::L) (s::R)=(s::M++[t])++[s] ∧
      (offShortAliasJoinedRim (s::L) (s::R)).dropLast=s::M++[t] ∧
      0<M.length ∧ (s::M++[t]).length+1=1+L.length+R.length := by
  obtain ⟨P,hP,hPos,hLen⟩ :=
    off_short_old_actual_distinct_compact_line s s y L R hL hR (by omega)
  cases P using List.reverseRecOn with
  | nil => simp at hPos
  | append_singleton M t ih =>
    have hs : offShortAliasJoinedRim (s::L) (s::R)=(s::M++[t])++[s] := by
      simpa only [List.cons_append,List.append_assoc] using hP
    have hm : (s::M++[t]).length+1=1+L.length+R.length := by
      simpa [List.cons_append,List.append_assoc] using hLen
    refine ⟨t,M,hs,?_,?_,hm⟩
    · rw [hs,List.dropLast_append_cons]
      simp only [List.dropLast_single,List.append_nil]
    · simp only [List.cons_append,List.length_cons,List.length_append,List.length_singleton,List.length_nil] at hm
      omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
