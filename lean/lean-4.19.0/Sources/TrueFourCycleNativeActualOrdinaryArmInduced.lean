module

public import TrueFourCycleNativeActualTwoSpokeOpenCore
@[expose] public section

/-! Absence of undeclared chords is a consequence of the two
real parent slots, not an independent planting event. The
one genuinely nonordinary rim is charged separately. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped List
noncomputable section

private theorem rank_zero_seed_end {E : Enrollment} {x y : ℕ} (h : edge x y∈E.seed) :
    E.rank x=0 ∧ E.rank y=0 := by
  have hh := E.seedInitial _ h
  rcases le_total x y with hxy|hyx
  · rwa [edge_of_le hxy] at hh
  · rw [edge_comm,edge_of_le hyx] at hh
    exact hh.symm

private theorem ordinary_older_neighbor_slot {E : Enrollment} {x y : ℕ}
    (h : edge x y∈E.ordinary) (hr : E.rank x<E.rank y) :
    x∈E.parents y := by
  rcases E.ordinaryShape x y h with a|a|a
  · obtain ⟨hp,hq⟩ := rank_zero_seed_end a
    omega
  · exact a.2
  · have := a.1
    omega

theorem ordinary_anchor_link_is_two_actual_backslots {E : Enrollment} {v a b : ℕ}
    (hv : E.rank v=0) (h : ascendingAnchorLink E v a b) :
    E.parents b={v,a} := by
  classical
  obtain ⟨⟨ha,_,_,_,hVB,hAB,_⟩,hRank⟩ := h
  have hv' : E.rank v<E.rank b := by omega
  have hs : ({v,a}:Finset ℕ)⊆E.parents b := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ordinary_older_neighbor_slot hVB hv'
    · exact ordinary_older_neighbor_slot hAB hRank
  apply (Finset.eq_of_subset_of_card_le hs ?_).symm
  have hSize : ({v,a}:Finset ℕ).card=2 := by simp [ha.symm]
  exact hSize ▸ E.parentBound b

/-- When a label is in the interior of a real ordinary anchor arm,
any earlier ordinary neighbor is either the anchor itself or its
predecessor on the arm. This rules out chords and off-arm joins
without any additional degree or codegree hypothesis. -/
theorem actual_ordinary_anchor_arm_older_neighbor
    {E : Enrollment} {v : ℕ} (hv : E.rank v=0)
    (root : ℕ) (l : List ℕ)
    (h : (root::l).IsChain (ascendingAnchorLink E v))
    {x w : ℕ} (hx : x∈l) (hw : E.rank w<E.rank x) (hwx : edge w x∈E.ordinary) :
    w=v ∨ [w,x]<:+:(root::l) := by
  classical
  induction l generalizing root with
  | nil => simp at hx
  | cons a rest ih =>
    obtain ⟨hh,hR⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hx
    · have hParent := ordinary_older_neighbor_slot hwx hw
      rw [ordinary_anchor_link_is_two_actual_backslots hv hh,Finset.mem_insert,Finset.mem_singleton] at hParent
      rcases hParent with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨[],rest,by simp⟩
    · rcases ih a hR hx with eq|hp
      · exact Or.inl eq
      · obtain ⟨left,right,hr⟩ := hp
        exact Or.inr ⟨root::left,right,congrArg (List.cons root) hr⟩

theorem clean_open_two_arms_no_hidden_ordinary_edge
    {E : Enrollment} {v a c x y : ℕ}
    (hv : E.rank v=0) (ha : E.rank a=0) (hc : E.rank c=0)
    (A : SeedAnchoredRimArm E v a x) (C : SeedAnchoredRimArm E v c y)
    {u w : ℕ} (hu : u=v ∨ u∈a::A.rest ∨ u∈c::C.rest)
    (hw : w=v ∨ w∈a::A.rest ∨ w∈c::C.rest) (h : edge u w∈E.ordinary) :
    edge u w∈E.seed ∨ u=v ∨ w=v ∨
      [u,w]<:+:(a::A.rest) ∨ [w,u]<:+:(a::A.rest) ∨
      [u,w]<:+:(c::C.rest) ∨ [w,u]<:+:(c::C.rest) := by
  have hA := ordinaryAnchorLink_simple_from_rank_zero hv ha A.rest A.edges A.simple
  have hC := ordinaryAnchorLink_simple_from_rank_zero hv hc C.rest C.edges C.simple
  rcases E.ordinaryShape u w h with hSeed|hUp|hDown
  · exact Or.inl hSeed
  · have hUp : E.rank u<E.rank w := hUp.1
    rcases hw with rfl|hw|hw
    · exact Or.inr (.inr (.inl rfl))
    · have hM : w∈A.rest := by
        rcases List.mem_cons.mp hw with rfl|h'
        · rw [ha] at hUp
          omega
        · exact h'
      rcases actual_ordinary_anchor_arm_older_neighbor hv a A.rest hA hM hUp h with eq|hh
      · exact .inr (.inl eq)
      · exact .inr (.inr (.inr (.inl hh)))
    · have hM : w∈C.rest := by
        rcases List.mem_cons.mp hw with rfl|h'
        · rw [hc] at hUp
          omega
        · exact h'
      rcases actual_ordinary_anchor_arm_older_neighbor hv c C.rest hC hM hUp h with eq|hh
      · exact .inr (.inl eq)
      · exact .inr (.inr (.inr (.inr (.inr (.inl hh)))))
  · have hDown : E.rank w<E.rank u := hDown.1
    have h' : edge w u∈E.ordinary := by rwa [edge_comm]
    rcases hu with rfl|hu|hu
    · exact .inr (.inl rfl)
    · have hM : u∈A.rest := by
        rcases List.mem_cons.mp hu with rfl|h'
        · rw [ha] at hDown
          omega
        · exact h'
      rcases actual_ordinary_anchor_arm_older_neighbor hv a A.rest hA hM hDown h' with eq|hh
      · exact .inr (.inr (.inl eq))
      · exact .inr (.inr (.inr (.inr (.inl hh))))
    · have hM : u∈C.rest := by
        rcases List.mem_cons.mp hu with rfl|h'
        · rw [hc] at hDown
          omega
        · exact h'
      rcases actual_ordinary_anchor_arm_older_neighbor hv c C.rest hC hM hDown h' with eq|hh
      · exact .inr (.inr (.inl eq))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hh)))))

end
end JSP960.TrueFourCycle
