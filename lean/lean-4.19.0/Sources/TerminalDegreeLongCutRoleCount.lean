module

public import TerminalDegreeLongActualQuotient
public import TerminalDegreeLongFullRoster
@[expose] public section

/-! A genuinely encoded long chronology with a frozen target has at
most the rooted-cut error factor n^σ physical labellings. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.TerminalInvariants
noncomputable section

theorem degree_long_cut_role_count
    {K B L n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : B+L+1≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D) (hSmall : D^(L+1)≤(n:ℝ)*t4CutP n)
    (hL : 0<L) (P : DegreeRolePlan (B+L+1) (L+1))
    (hChild : ∀ i,(P i).1=degreeLongBirthRole B L i)
    (h1 : ∀ i,(P i).2.1<(P i).1) (h2 : ∀ i,(P i).2.2<(P i).1)
    (hDistinct : ∀ i,(P i).2.1≠(P i).2.2)
    (hPrev : ∀ i,0 < i.val→(P i).2.1.val=B+i.val-1 ∨ (P i).2.2.val=B+i.val-1)
    (ρ : Fin (B+L+1)→Fin n) :
    t4RootedTemplateCount (degreeLongRootRoles B L) ρ
      (degreeRoleTestEdges P (degreeLongRootRoles B L)) g < (n:ℝ)^σ := by
  classical
  let R := degreeLongRootRoles B L
  let E := degreeRoleTestEdges P R
  let δ := degreeLongMarkerBoundary P
  have hδ : δ≤1 := degree_long_marked_boundary_at_most_one hL P (hPrev (Fin.last L) hL)
  have hOrd (e : Fin (B+L+1)×Fin (B+L+1)) (he : e∈E) : e.1<e.2 := by
    have hh := (mem_filter.mp he).1
    obtain ⟨i,_,he⟩ := mem_biUnion.mp hh
    rcases mem_insert.mp he with ha|ha
    · rw [ha]
      simp [degreeRoleNormalize,min_eq_right (h1 i).le,max_eq_left (h1 i).le,h1 i]
    · rw [mem_singleton.mp ha]
      simp [degreeRoleNormalize,min_eq_right (h2 i).le,max_eq_left (h2 i).le,h2 i]
  have hFull : t4RootedLocalScale n (t4CutP n) R E (univ \ R)=
      D^(L+1)/((n:ℝ)*(t4CutP n)^δ) := by
    unfold t4RootedLocalScale
    rw [degree_full_exposed,show E.card=2*(L+1)-δ from degree_long_full_edge_card P hChild h1 h2 hDistinct]
    rw [show (univ \ R).card=L from degree_long_full_free_roles B L]
    apply (eq_div_iff (by positivity)).2
    rw [hD,mul_pow,←pow_mul]
    have hpow : 2*(L+1)-δ+δ=2*(L+1) := by omega
    calc
      _=(n:ℝ)^(L+1)*(t4CutP n)^(2*(L+1)-δ+δ) := by
        rw [pow_add,pow_one]
        ring
      _=_ := by rw [hpow]
  apply degree_long_recipe_cut_count hCut hk hn hp hp1 hD hD1 hδ hSmall R E hOrd ρ hFull
  · simp [t4RootedLocalScale,degree_full_exposed]
  · intro F hF hProper
    exact degree_long_role_actual_quotient hL P hChild h1 h2 hDistinct hPrev F hF hProper

#print axioms degree_long_cut_role_count
end
end JSP960.TerminalDegreeAdaptive
