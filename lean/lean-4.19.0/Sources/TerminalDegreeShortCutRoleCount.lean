module

public import TerminalDegreeShortRoleRoster
@[expose] public section

/-! Actual short route cutoff counting, including the initial random
neighbour as a free vertex and its seed edge as a positive test. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline
noncomputable section

theorem degree_short_root_mark_ne (m : ℕ) : degreeShortRoot m≠degreeShortMark m := by
  intro h
  have hh := congrArg Fin.val h
  change 0=m+2 at hh
  omega

theorem degree_short_free_count (m : ℕ) :
    (univ \ degreeShortRootRoles m).card=m+1 := by
  classical
  have hC : (degreeShortRootRoles m).card=2 := by
    simp [degreeShortRootRoles,degree_short_root_mark_ne]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hC]
  omega

theorem degree_short_orientation {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (h1 : ∀ i,(P i).2.1<(P i).1) (h2 : ∀ i,(P i).2.2<(P i).1)
    (e : Fin (m+3)×Fin (m+3)) (he : e∈degreeShortEdges P) : e.1<e.2 := by
  classical
  have hb := (mem_erase.mp he).2
  rcases mem_insert.mp hb with h|h
  · rw [h]
    change 0 < (1:ℕ)
    decide
  · exact degree_role_edges_orientation P h1 h2 e h

theorem degree_short_role_actual_quotient {m : ℕ} (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) (F : Finset (Fin (m+3)))
    (hF : F⊆univ \ degreeShortRootRoles m) :
    (exposedTestEdges (degreeShortEdges P) (degreeShortRootRoles m) F).card≤
      2*F.card+1-degreeShortBoundary P := by
  classical
  have hδ : degreeShortBoundary P≤1 := by unfold degreeShortBoundary; split <;> decide
  have hNo : (degreeShortRoot m,degreeShortMark m)∉degreeShortEdges P :=
    fun h=> (mem_erase.mp h).1 rfl
  refine degree_short_rooted_indegree_deficit
    (fun v=>Fin.zero_le v) (fun v=>Fin.le_last v) (degreeShortEdges P)
    (degree_short_orientation P h1 h2) hNo ?_ hδ (degree_short_last_indegree P hChild h1 h2) F hF
  intro v _
  refine (card_le_card ?_).trans (degree_short_base_indegree P hChild h1 h2 v)
  intro e he
  exact mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩

theorem degree_short_cut_role_count {K m n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : m+3≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2) (hD1 : 1≤D)
    (P : DegreeRolePlan (m+3) (m+1))
    (hChild : ∀ i,(P i).1.val=2+i.val) (h1 : ∀ i,(P i).2.1<(P i).1)
    (h2 : ∀ i,(P i).2.2<(P i).1) (hDistinct : ∀ i,(P i).2.1≠(P i).2.2)
    (ρ : Fin (m+3)→Fin n) :
    t4RootedTemplateCount (degreeShortRootRoles m) ρ (degreeShortEdges P) g /
      ((n:ℝ)*t4CutP n) ≤ (n:ℝ)^σ*D^(m+1)/((n:ℝ)*t4CutP n) := by
  classical
  let R := degreeShortRootRoles m
  let E := degreeShortEdges P
  let δ := degreeShortBoundary P
  have hδ : δ≤1 := by unfold δ degreeShortBoundary; split <;> decide
  have hFull : (n:ℝ)^(univ \ R).card*(t4CutP n)^E.card =
      ((n:ℝ)*t4CutP n)*D^(m+1)/((n:ℝ)*(t4CutP n)^δ) := by
    rw [show (univ \ R).card=m+1 from degree_short_free_count m,
      show E.card=2*(m+1)+1-δ from degree_short_edge_roster P hChild h1 h2 hDistinct]
    apply (eq_div_iff (by positivity)).2
    rw [hD,mul_pow,←pow_mul]
    have hpow : 2*(m+1)+1-δ+δ=2*(m+1)+1 := by omega
    calc
      _=(n:ℝ)^(m+1)*(n:ℝ)*(t4CutP n)^(2*(m+1)+1-δ+δ) := by
        rw [pow_add]
        ring
      _=_ := by rw [hpow,pow_succ]; ring
  apply degree_short_recipe_cut_count hCut hk hn hp hp1 hD hD1 (by positivity)
    hδ R E (degree_short_orientation P h1 h2) ρ hFull
  exact fun F hF=>degree_short_role_actual_quotient P hChild h1 h2 F hF

#print axioms degree_short_cut_role_count
end
end JSP960.TerminalDegreeAdaptive
