module

public import CriticalQueryTrueResidualForestChordMarkedL2
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V X : Type*}

theorem forest_step_ball_compose (A : V→Finset V) (a b c : V) (r s : ℕ)
    (h : b∈forestStepBall A a r) (h' : c∈forestStepBall A b s) :
    c∈forestStepBall A a (r+s) := by
  classical
  induction s generalizing c with
  | zero =>
    have hc : c=b := mem_singleton.mp h'
    subst c
    simpa only [Nat.add_zero] using h
  | succ s ih =>
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp h'
    change c∈forestStepBall A a ((r+s)+1)
    exact mem_biUnion.mpr ⟨v,ih v hv,he⟩

theorem forest_step_ball_reverse (A : V→Finset V) (hA : ∀ a b,b∈A a → a∈A b)
    (a b : V) (r : ℕ) (h : b∈forestStepBall A a r) :
    a∈forestStepBall A b r := by
  classical
  induction r generalizing b with
  | zero =>
    change b∈({a} : Finset V) at h
    change a∈({b} : Finset V)
    rw [mem_singleton.mp h]
    exact mem_singleton_self a
  | succ r ih =>
    obtain ⟨v,hv,he⟩ := mem_biUnion.mp h
    have hh := ih v hv
    have h1 : v∈forestStepBall A b 1 := by
      apply mem_biUnion.mpr
      rcases mem_insert.mp he with rfl|he
      · exact ⟨b,mem_singleton_self _,mem_insert_self _ _⟩
      · exact ⟨b,mem_singleton_self _,mem_insert_of_mem (hA v b he)⟩
    have h := forest_step_ball_compose A b v a 1 r h1 hh
    rwa [show 1+r=r+1 from by omega] at h

theorem forest_chart_chain_some_end (A : ForestMarkedChart V X) (p : V) (q : Option V)
    (l : List V) (h : forestChartChain A (some p) l q) :
    ∃ b,q=some b := by
  induction l generalizing p with
  | nil => exact ⟨p,h.symm⟩
  | cons v l ih => exact ih v h.2

section Physical
variable [DecidableEq X]
theorem forest_actual_trace_in_ball (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (a i : ForestPosition t) (l : List (ForestPosition t))
    (h : forestChartChain (forestPhysicalMarkedChart H G t) (some a) l (some i)) :
    i∈forestStepBall (forestTemplateNeighbors t) a l.length := by
  classical
  induction l using List.reverseRecOn generalizing i with
  | nil =>
    have he : some a=some i := h
    exact mem_singleton.mpr (Option.some.inj he).symm
  | append_singleton l v ih =>
    obtain ⟨hp,hi⟩ := (forest_chart_chain_snoc _ (some a) (some i) l v).mp h
    obtain ⟨b,hb⟩ := forest_chart_chain_some_end _ a _ l hp
    rw [hb] at hp
    have heb := ih b hp
    have hab : v∈forestTemplateNeighbors t b := mem_filter.mpr
      ⟨mem_univ _,(forest_position_adj_symm t v b).mp (forest_pos_parent_is_edge t v b hb).1⟩
    have hIv : i=v := Option.some.inj hi
    subst i
    rw [List.length_append,List.length_singleton]
    exact mem_biUnion.mpr ⟨b,heb,mem_insert_of_mem hab⟩

end Physical

variable [DecidableEq V]

/-- If each retained chart link inside a piece follows at most L physical
steps, every vertex is in the original ball of its piece root of radius
|T|L. The proof charges one vertex per strict rank decrease. -/
theorem forest_chart_piece_root_in_ball (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (r : V→ℕ) (hC : C.Valid H T r) (A : V→Finset V)
    (L : ℕ) (hA : ∀ i∈T,∀ j,C.parent i=some j → i∈forestStepBall A j L)
    (i : V) (hi : i∈T) :
    i∈forestStepBall A (forestChartRoot C r i) (T.card*L) := by
  classical
  let Small := fun k=>T.filter (fun j=>r j≤k)
  have hh : ∀ n i, i∈T → r i=n →
      i∈forestStepBall A (forestChartRoot C r i) ((Small n).card*L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi hn
      cases hp : C.parent i with
      | none =>
        have he : forestChartRoot C r i=i := by
          unfold forestChartRoot
          rw [forestChartRootFuel,hp]
          rfl
        rw [he]
        apply forest_step_ball_mono A i 0 _ (Nat.zero_le _)
        exact mem_singleton_self _
      | some j =>
        obtain ⟨hj,hr⟩ := hC.1 i hi j hp
        have hRank : r j<n := hn ▸ hr
        have hj' := ih (r j) hRank j hj rfl
        rw [forest_chart_parent_same_piece C H T r hC i hi j hp] at hj'
        have he : (Small (r j)).card < (Small n).card := by
          apply card_lt_card
          rw [ssubset_iff_subset_ne]
          refine ⟨?_,?_⟩
          · intro v hv
            exact mem_filter.mpr ⟨(mem_filter.mp hv).1,((mem_filter.mp hv).2).trans hRank.le⟩
          · intro he
            have hI : i∈Small n := mem_filter.mpr ⟨hi,hn.le⟩
            rw [←he] at hI
            exact (Nat.not_le_of_lt hr) (mem_filter.mp hI).2
        have hh := forest_step_ball_compose A (forestChartRoot C r i) j i _ L hj' (hA i hi j hp)
        apply forest_step_ball_mono A _ _ _ _ hh
        rw [←Nat.succ_mul]
        exact Nat.mul_le_mul_right _ he
  apply forest_step_ball_mono A _ _ _ _ (hh (r i) i hi rfl)
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem forest_chart_piece_diameter_ball (C : ForestMarkedChart V X) (H : Finset X)
    (T : Finset V) (r : V→ℕ) (hC : C.Valid H T r) (A : V→Finset V)
    (hSym : ∀ a b,b∈A a → a∈A b)
    (L : ℕ) (hA : ∀ i∈T,∀ j,C.parent i=some j → i∈forestStepBall A j L)
    (a i j : V) (hi : i∈forestChartPiece C T r a) (hj : j∈forestChartPiece C T r a) :
    j∈forestStepBall A i (2*T.card*L) := by
  obtain ⟨hi,hir⟩ := mem_filter.mp hi
  obtain ⟨hj,hjr⟩ := mem_filter.mp hj
  have hI := forest_chart_piece_root_in_ball C H T r hC A L hA i hi
  have hJ := forest_chart_piece_root_in_ball C H T r hC A L hA j hj
  rw [hir] at hI
  rw [hjr] at hJ
  have h := forest_step_ball_compose A i a j _ _ (forest_step_ball_reverse A hSym a i _ hI) hJ
  rw [two_mul,Nat.add_mul]
  exact h

end
end JSP960.CriticalQuery.FixedSample

