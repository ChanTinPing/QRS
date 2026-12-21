module

public import CriticalQueryTrueResidualForestChordPromote
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample

/-- Re-root a single tree at any marked vertex by promoting, then
reversing, only the successive edges of the original root-to-mark path. -/
theorem forest_mark_reroot_with_fuel (n : ℕ) :
    ∀ (c : ForestShape) (i : ForestPosition (ForestTop c)),
      forestPosDepth (ForestTop c) i≤n →
        ∃ c', ∃ E : ForestPosition (ForestTop c) ≃ ForestPosition (ForestTop c'),
          (∀ x y,forestPosAdj (ForestTop c) x y ↔ forestPosAdj (ForestTop c') (E x) (E y)) ∧
          E i=Sum.inl () := by
  induction n with
  | zero =>
    intro c i hi
    rcases i with u|(i|i)
    · exact ⟨c,Equiv.refl _,fun _ _=>Iff.rfl,rfl⟩
    · change forestPosDepth c i+1≤0 at hi
      omega
    · exact nomatch i
  | succ n ih =>
    intro c i hi
    rcases i with u|(i|i)
    · exact ⟨c,Equiv.refl _,fun _ _=>Iff.rfl,rfl⟩
    · obtain ⟨a,b,C,q,hq⟩ := forest_promote_containing_tree c i
      let D := C.cons (ForestRootChart.refl .nil)
      let E := D.equiv.trans (forest_root_flip a b)
      let i' := E (.inr (.inl i))
      have hdep : forestPosDepth (ForestTop (.cons b a)) i'=forestPosDepth c i := by
        have he := C.depth i
        rw [hq] at he
        change forestPosDepth (ForestTop (.cons b a))
          (forest_root_flip a b (.inr (.inl (C.equiv i))))=_
        rw [hq,he]
        rcases q with u|q <;> rfl
      have hi' : forestPosDepth (ForestTop (.cons b a)) i'≤n := by
        rw [hdep]
        change forestPosDepth c i+1≤n+1 at hi
        omega
      obtain ⟨c',F,hF,hmark⟩ := ih (.cons b a) i' hi'
      exact ⟨c',E.trans F,fun x y=>(D.adj x y).trans ((forest_root_flip_adj a b _ _).trans (hF _ _)),hmark⟩
    · exact nomatch i

theorem forest_mark_reroot (c : ForestShape) (i : ForestPosition (ForestTop c)) :
    ∃ c', ∃ E : ForestPosition (ForestTop c) ≃ ForestPosition (ForestTop c'),
      (∀ x y,forestPosAdj (ForestTop c) x y ↔ forestPosAdj (ForestTop c') (E x) (E y)) ∧
      E i=Sum.inl () :=
  forest_mark_reroot_with_fuel _ c i le_rfl


open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem forest_hom_reroot_total_count (H : Finset X) (G : SimpleGraph X) (t s : ForestShape)
    (E : ForestPosition t ≃ ForestPosition s)
    (hE : ∀ i j,forestPosAdj t i j ↔ forestPosAdj s (E i) (E j)) (i : ForestPosition t) :
    (forestLabelings H G t none).card=(forestLabelings H G s none).card := by
  have h1 := sum_card_fiberwise_eq_card_filter (forestLabelings H G t none)
    (univ : Finset X) (fun a=>forestPosLabel t a i)
  have h2 := sum_card_fiberwise_eq_card_filter (forestLabelings H G s none)
    (univ : Finset X) (fun a=>forestPosLabel s a (E i))
  simp at h1 h2
  rw [←h1,←h2]
  exact sum_congr rfl (fun x _=>forest_hom_reroot_count H G t s E hE i x)

/-- Every marked vertex of an actual uniform host homomorphism tree has
a normalized first-root partition representation; no arbitrary mark
marginal is assumed comparable with a first-root one. -/
theorem forest_mark_actual_density (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (i : ForestPosition (ForestTop c))
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hS : 0<(forestLabelings H G (ForestTop c) none).card) :
    ∃ c',
    let A := forestAdjMatrix G
    let B := forestBranchPsi H (forestHostStationary H A) (forestHostTransition H A) (forestHostField H A D) c'
    (ForestTop c).mass=(ForestTop c').mass ∧
    ∀ x∈H, (H.card:ℝ) *
      ((((forestLabelings H G (ForestTop c) none).filter (fun a=>forestPosLabel (ForestTop c) a i=x)).card:ℝ) /
        ((forestLabelings H G (ForestTop c) none).card:ℝ)) =
      B x / forestExpect H (fun _=>1/(H.card:ℝ)) B := by
  classical
  obtain ⟨c',E,hE,hmark⟩ := forest_mark_reroot c i
  have hT := forest_hom_reroot_total_count H G _ _ E hE i
  have hCard := Fintype.card_congr E
  rw [forest_position_card,forest_position_card] at hCard
  refine ⟨c',hCard,fun x hx=>?_⟩
  have hr := forest_hom_reroot_count H G _ _ E hE i x
  rw [hmark] at hr
  rw [hr,hT]
  exact forest_actual_root_density H G D c' .nil hD hN hd hav (hT ▸ hS) x hx

end
end JSP960.CriticalQuery.FixedSample
