module

public import TerminalDegreeFixedFocusDrop
@[expose] public section

/-! Both clipping input foci are determined by the early three-part
clock word. In particular no unfrozen late birth can migrate into the
cutoff root roster as another continuation is chosen. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_fork_right_take_mem {X : Type*} (P Q T : List X) (d : ℕ) :
    ∀ x∈(P++T).take (min d P.length+(d-P.length-Q.length)),x∈(P++Q++T).take d := by
  intro x hx
  by_cases hh : d≤P.length
  · have hSub : d-P.length-Q.length=0 := by omega
    rw [min_eq_left hh,hSub,Nat.add_zero,List.take_append_of_le_length hh] at hx
    rw [List.take_append]
    apply List.mem_append_left
    rwa [List.take_append_of_le_length hh]
  · have hh' : P.length≤d := by omega
    rw [min_eq_right hh',List.take_append] at hx
    rw [List.take_append]
    rcases List.mem_append.mp hx with hP|hQ
    · exact List.mem_append_left _ (by
        rw [List.take_append,List.take_of_length_le hh']
        exact List.mem_append_left _ (List.mem_of_mem_take hP))
    · have hR : d-(P++Q).length=d-P.length-Q.length := by simp [Nat.sub_sub]
      rw [hR]
      have hTake : P.length+(d-P.length-Q.length)-P.length = d-P.length-Q.length := by omega
      rw [hTake] at hQ
      exact List.mem_append_right _ hQ

theorem degree_focus_guard_at_take
    (c : Call R g os L) (p : List (OfferType os)) (n : ℕ) (U : Finset ℕ)
    (hU : focusInside c U) (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c p,BornOver o (born o)) :
    degreeFocusVertices (follow c (p.take n)) ⊆
      U∪(((ancestryAddresses c p).map born).take n).toFinset := by
  classical
  have hZ' (o) (ho : o∈ancestryAddresses c (p.take n)) : BornOver o (born o) := by
    rw [degree_ancestry_take] at ho
    exact hZ _ (List.mem_of_mem_take ho)
  have hC := degree_follow_boundaries c (p.take n) U hU born hZ'
  rw [degree_ancestry_take,List.map_take] at hC
  intro x hx
  obtain ⟨e,he,hm⟩:=mem_biUnion.mp hx
  rcases mem_insert.mp hm with rfl|hm
  · exact (hC e he).1
  · exact (mem_singleton.mp hm).symm ▸ (hC e he).2

theorem degree_two_clipped_foci_are_early
    (c : Call R g os L) (h a b : List (OfferType os)) (d : ℕ)
    (U : Finset ℕ) (hU : focusInside c U)
    (born : Address R g os L→ℕ)
    (hZ : ∀ o∈ancestryAddresses c (h++a)++ancestryAddresses c (h++b),BornOver o (born o))
    (P Q T : List (ℕ×ℕ×ℕ))
    (hHp : P.map Prod.fst=(ancestryAddresses c h).map born)
    (hQa : Q.map Prod.fst=(ancestryAddresses (follow c h) a).map born)
    (hTb : T.map Prod.fst=(ancestryAddresses (follow c h) b).map born) :
    let j := min d P.length+(d-P.length-Q.length)
    degreeFocusVertices (follow c ((h++a).take d)) ∪
    degreeFocusVertices (follow c ((h++b).take j)) ⊆
      U∪(((P++Q++T).take d).map Prod.fst).toFinset := by
  classical
  dsimp only
  have hLeft (o) (ho : o∈ancestryAddresses c (h++a)) : BornOver o (born o) :=
    hZ _ (List.mem_append_left _ ho)
  have hRight (o) (ho : o∈ancestryAddresses c (h++b)) : BornOver o (born o) :=
    hZ _ (List.mem_append_right _ ho)
  have h1 := degree_focus_guard_at_take c (h++a) d U hU born hLeft
  have h2 := degree_focus_guard_at_take c (h++b) (min d P.length+(d-P.length-Q.length)) U hU born hRight
  have hT1 : (P++Q).map Prod.fst=(ancestryAddresses c (h++a)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hQa]
  have hT2 : (P++T).map Prod.fst=(ancestryAddresses c (h++b)).map born := by
    rw [degree_ancestry_append,List.map_append,List.map_append,hHp,hTb]
  rw [←hT1,←List.map_take] at h1
  rw [←hT2,←List.map_take] at h2
  intro x hx
  rcases mem_union.mp hx with hh|hh
  · rcases mem_union.mp (h1 hh) with hU'|hh
    · exact mem_union_left _ hU'
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hh)
      apply mem_union_right
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨q,?_,rfl⟩
      rw [List.take_append]
      exact List.mem_append_left _ hq
  · rcases mem_union.mp (h2 hh) with hU'|hh
    · exact mem_union_left _ hU'
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hh)
      exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨q,degree_fork_right_take_mem P Q T d q hq,rfl⟩))

#print axioms degree_two_clipped_foci_are_early
end
end JSP960.TerminalDegreeAdaptive
