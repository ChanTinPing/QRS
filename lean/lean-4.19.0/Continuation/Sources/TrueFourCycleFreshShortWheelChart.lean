module

public import TrueFourCycleFreshShortWheelRoster
public import BookPrivateCavityWheelCombinatorics
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section

/-- The decoded cyclic rim has no repeated label after removing the
prescribed duplicate meeting copy. The same host contains its exact
wheel roster, including the closing parent rim for distinct starts. -/
theorem off_fresh_short_chart_wheel
    {N r u : ℕ} (g : Graph) (rim : Fin (r+3) → Fin N)
    (hInj : Function.Injective rim) (hHub : ∀ i, (rim i).val≠u)
    (hSpoke : ∀ i, edge u (rim i).val∈g.toFinset)
    (hRim : ∀ i, edge (rim i).val (rim (rimNext i)).val∈g.toFinset) :
    let W : WheelEmbedding N r u := ⟨⟨rim,hInj⟩,hHub⟩
    wheelRequired W ⊆ g.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  intro W
  refine ⟨?_,wheelRequired_card W⟩
  intro e he
  rw [wheelRequired,Finset.mem_union,wheelSpokes,wheelRim] at he
  rcases he with he|he
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact hSpoke i
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    exact hRim i

/-- The only wraparound tested by the wheel constructor is the actual
fixed closing edge. All other rim edges come from the two-arm link tape. -/
theorem off_fresh_short_chart_close
    {N r : ℕ} (g : Graph) (rim : Fin (r+3) → Fin N)
    (hPath : ∀ (i : Fin (r+3)) (hi : i.val+1<r+3),
      edge (rim i).val (rim ⟨i.val+1,hi⟩).val∈g.toFinset)
    (hClose : edge (rim (Fin.last (r+2))).val (rim 0).val∈g.toFinset)
    (i : Fin (r+3)) :
    edge (rim i).val (rim (rimNext i)).val∈g.toFinset := by
  by_cases hi : i.val+1<r+3
  · rw [rimNext,dite_eq_left hi]
    exact hPath i hi
  · have hlast : i = Fin.last (r+2) := by
      apply Fin.ext
      have := i.isLt
      change i.val = r+2
      omega
    rw [rimNext,dite_eq_right hi,hlast]
    exact hClose

/-- Every label on a literal wheel edge is the hub or on the rim. -/
theorem off_fresh_short_wheel_edge_ends {N r u : ℕ} (W : WheelEmbedding N r u)
    (e : Edge) (he : e∈wheelRequired W) (x : ℕ) (hx : endpointOf e x) :
    x=u ∨ ∃ j, (W.rim j).val=x := by
  rw [wheelRequired,Finset.mem_union,wheelSpokes,wheelRim] at he
  rcases he with he|he
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    change endpointOf (edge u (W.rim i).val) x at hx
    have hh : x=u ∨ x=(W.rim i).val := by
      rcases le_total u (W.rim i).val with h|h
      · simpa [endpointOf,edge_of_le h,eq_comm] using hx
      · rw [edge_comm u (W.rim i).val,edge_of_le h] at hx
        simpa [endpointOf,eq_comm,or_comm] using hx
    exact hh.elim Or.inl (fun h => Or.inr ⟨i,h.symm⟩)
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    change endpointOf (edge (W.rim i).val (W.rim (rimNext i)).val) x at hx
    have hh : x=(W.rim i).val ∨ x=(W.rim (rimNext i)).val := by
      rcases le_total (W.rim i).val (W.rim (rimNext i)).val with h|h
      · simpa [endpointOf,edge_of_le h,eq_comm] using hx
      · rw [edge_comm (W.rim i).val (W.rim (rimNext i)).val,edge_of_le h] at hx
        simpa [endpointOf,eq_comm,or_comm] using hx
    exact Or.inr (hh.elim (fun h => ⟨i,h.symm⟩) (fun h => ⟨rimNext i,h.symm⟩))

/-- In the same-start nonempty chart, attach the incoming parent's
distinct third vertex with its two literal spokes. -/
theorem off_fresh_short_wheel_add_parent {N r u : ℕ} (g : Graph)
    (W : WheelEmbedding N r u) (x : ℕ) (j : Fin (r+3))
    (hU : x≠u) (hR : ∀ i, (W.rim i).val≠x)
    (hG : wheelRequired W⊆g.toFinset)
    (h₁ : edge u x∈g.toFinset) (h₂ : edge (W.rim j).val x∈g.toFinset)
    [DecidableEq Edge] :
    let S := insert (edge u x) (insert (edge (W.rim j).val x) (wheelRequired W))
    S⊆g.toFinset ∧ S.card=2*(r+4) := by
  classical
  intro S
  have hx (v : ℕ) : endpointOf (edge v x) x := by
    rcases le_total v x with h|h
    · simp [endpointOf,edge_of_le h]
    · rw [edge_comm v x,edge_of_le h]
      simp [endpointOf]
  have hNew (v : ℕ) : edge v x∉wheelRequired W := by
    intro he
    rcases off_fresh_short_wheel_edge_ends W _ he x (hx v) with h|⟨i,hi⟩
    · exact hU h
    · exact hR i hi
  have hNe : edge u x ≠ edge (W.rim j).val x := by
    intro he
    rcases edge_eq_iff.mp he with h|h
    · exact W.noHub j h.1.symm
    · exact hU h.1.symm
  refine ⟨Finset.insert_subset ?_ (Finset.insert_subset ?_ ?_), ?_⟩
  · simpa only [List.mem_toFinset] using h₁
  · simpa only [List.mem_toFinset] using h₂
  · simpa only [Finset.subset_iff,List.mem_toFinset] using hG
  change (insert (edge u x) (insert (edge (W.rim j).val x) (wheelRequired W))).card=_
  rw [Finset.card_insert_of_notMem (by simp [hNe,hNew]),
    Finset.card_insert_of_notMem (hNew _), wheelRequired_card]
  omega

/-- Turn the literal list of actual rim labels into the typed wheel
index; the only permitted repeated meeting copy has already been cut
by the original atlas encoder. -/
theorem off_fresh_short_chart_of_nodup_list {N r u : ℕ} (g : Graph)
    (L : List (Fin N)) (hLen : L.length=r+3) (hN : L.Nodup)
    (hHub : ∀ v∈L,v.val≠u)
    (hSpoke : ∀ v∈L,edge u v.val∈g.toFinset)
    (hPath : ∀ (i : Fin (r+3)) (hi : i.val+1<r+3),
      let a := L.get (Fin.cast hLen.symm i)
      let b := L.get (Fin.cast hLen.symm ⟨i.val+1,hi⟩)
      edge a.val b.val∈g.toFinset)
    (hClose :
      edge (L.get (Fin.cast hLen.symm (Fin.last (r+2)))).val
        (L.get (Fin.cast hLen.symm 0)).val∈g.toFinset) :
    ∃ W : WheelEmbedding N r u,
      (∀ i, W.rim i = L.get (Fin.cast hLen.symm i)) ∧
      wheelRequired W ⊆ g.toFinset ∧ (wheelRequired W).card=2*(r+3) := by
  let R (i : Fin (r+3)) := L.get (Fin.cast hLen.symm i)
  have hR : Function.Injective R := by
    intro i j hij
    have hc := (List.nodup_iff_injective_get.mp hN) hij
    exact Fin.ext (congrArg (@Fin.val L.length) hc)
  have hU (i : Fin (r+3)) := hHub (R i) (List.get_mem L _)
  have hS (i : Fin (r+3)) := hSpoke (R i) (List.get_mem L _)
  exact ⟨⟨⟨R,hR⟩,hU⟩,fun _=>rfl,
    off_fresh_short_chart_wheel g R hR hU hS (off_fresh_short_chart_close g R hPath hClose)⟩

end
end JSP960.TrueFourCycle
