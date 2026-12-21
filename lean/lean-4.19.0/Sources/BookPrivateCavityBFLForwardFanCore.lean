module

public import RemovalTerminalLawEarlyTrackingBFLBalance
public import BookJointSurvivalGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

open scoped BigOperators

def fanPrevious {k : ℕ} (i : Fin (k+1)) : Fin (k+1) :=
  ⟨i.1-1,by omega⟩

def fanIncomingSlots {k : ℕ} (A : Finset (Fin (k+1))) : Finset (Fin (k+1)) :=
  A.filter (fun i => i=0 ∨ fanPrevious i ∈ A)

def fanSideSlots {k : ℕ} (A : Finset (Fin (k+1))) : ℕ :=
  A.card+(fanIncomingSlots A).card+(if Fin.last k ∈ A then 1 else 0)

theorem fan_side_slots_full (k : ℕ) : fanSideSlots (Finset.univ : Finset (Fin (k+1))) =
    2*(k+1)+1 := by
  simp [fanSideSlots,fanIncomingSlots]
  omega

theorem fan_side_slots_proper {k : ℕ} (A : Finset (Fin (k+1)))
    (hA : A ≠ Finset.univ) : fanSideSlots A ≤ 2*A.card := by
  classical
  have hsub : fanIncomingSlots A ⊆ A := Finset.filter_subset _ _
  have h0 := Finset.card_le_card hsub
  by_cases hlast : Fin.last k ∈ A
  · let B := Finset.univ \ A
    have hB : B.Nonempty := by
      apply Finset.ne_empty_iff_nonempty.mp
      intro h
      exact hA (Finset.eq_univ_iff_forall.mpr (fun i => by
        by_contra hn
        have hi : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
        rw [h] at hi
        simp at hi))
    let j := B.max' hB
    have hj : j ∈ B := Finset.max'_mem _ _
    have hjN : j ∉ A := (Finset.mem_sdiff.mp hj).2
    have hjk : j.1 < k := by
      have hle := j.2
      by_contra hn
      have he : j = Fin.last k := Fin.ext (by dsimp; omega)
      exact hjN (he ▸ hlast)
    let i : Fin (k+1) := ⟨j.1+1,by omega⟩
    have hi : i ∈ A := by
      by_contra hn
      have hmem : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
      have hb : i ≤ j := Finset.le_max' _ _ hmem
      change j.1+1 ≤ j.1 at hb
      omega
    have hiN : i ∉ fanIncomingSlots A := by
      intro hh
      rcases (Finset.mem_filter.mp hh).2 with h | h
      · have hh := congrArg Fin.val h
        change j.1+1=0 at hh
        omega
      · have he : fanPrevious i = j := Fin.ext (by dsimp [fanPrevious,i])
        exact hjN (he ▸ h)
    have hstrict : fanIncomingSlots A ⊂ A := by
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨hsub,fun h => hiN (h.symm ▸ hi)⟩
    have hc := Finset.card_lt_card hstrict
    rw [fanSideSlots,ite_eq_left hlast]
    omega
  · rw [fanSideSlots,ite_eq_right hlast]
    omega

/-- A side core on distinct free vertices, with separated spoke hub and
two path anchors; arbitrary increasing or gapped physical labels work. -/
structure ForwardSideFan (k : ℕ) where
  label : Fin (k+1) ↪ ℕ
  hub : ℕ
  left : ℕ
  right : ℕ
  hub_ne_left : hub ≠ left
  hub_ne_right : hub ≠ right
  left_ne_right : left ≠ right
  free_ne_hub : ∀ i, label i ≠ hub
  free_ne_left : ∀ i, label i ≠ left
  free_ne_right : ∀ i, label i ≠ right

def ForwardSideFan.predecessor {k : ℕ} (P : ForwardSideFan k) (i : Fin (k+1)) : ℕ :=
  if i=0 then P.left else P.label (fanPrevious i)

def ForwardSideFan.spoke {k : ℕ} (P : ForwardSideFan k) (i : Fin (k+1)) : Edge :=
  edge P.hub (P.label i)

def ForwardSideFan.incoming {k : ℕ} (P : ForwardSideFan k) (i : Fin (k+1)) : Edge :=
  edge (P.predecessor i) (P.label i)

def ForwardSideFan.final {k : ℕ} (P : ForwardSideFan k) : Edge :=
  edge (P.label (Fin.last k)) P.right

def ForwardSideFan.edges {k : ℕ} (P : ForwardSideFan k) : Finset Edge :=
  (Finset.univ.image P.spoke ∪ Finset.univ.image P.incoming) ∪ {P.final}

def ForwardSideFan.vertices {k : ℕ} (P : ForwardSideFan k) (A : Finset (Fin (k+1))) : Finset ℕ :=
  {P.hub,P.left,P.right} ∪ A.image P.label

def ForwardSideFan.subEdges {k : ℕ} (P : ForwardSideFan k) (A : Finset (Fin (k+1))) : Finset Edge :=
  P.edges.filter (fun e => e.1 ∈ P.vertices A ∧ e.2 ∈ P.vertices A)

variable {k : ℕ} (P : ForwardSideFan k)

theorem ForwardSideFan.label_mem_vertices {i : Fin (k+1)} {A : Finset (Fin (k+1))} :
    P.label i ∈ P.vertices A ↔ i ∈ A := by
  unfold ForwardSideFan.vertices
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image]
  constructor
  · rintro (h | ⟨j,hj,hji⟩)
    · rcases h with h | h | h
      · exact (P.free_ne_hub i h).elim
      · exact (P.free_ne_left i h).elim
      · exact (P.free_ne_right i h).elim
    · exact (P.label.injective hji) ▸ hj
  · intro h
    exact Or.inr ⟨i,h,rfl⟩

theorem edge_endpoints_mem {u v : ℕ} (A : Finset ℕ) :
    (edge u v).1 ∈ A ∧ (edge u v).2 ∈ A ↔ u ∈ A ∧ v ∈ A := by
  rcases le_total u v with h | h
  · simp [edge_of_le h]
  · rw [edge_comm u v,edge_of_le h]
    exact and_comm

theorem ForwardSideFan.predecessor_ne_hub (i : Fin (k+1)) :
    P.predecessor i ≠ P.hub := by
  unfold ForwardSideFan.predecessor
  split
  · exact P.hub_ne_left.symm
  · exact P.free_ne_hub _

theorem ForwardSideFan.predecessor_ne_right (i : Fin (k+1)) :
    P.predecessor i ≠ P.right := by
  unfold ForwardSideFan.predecessor
  split
  · exact P.left_ne_right
  · exact P.free_ne_right _

theorem ForwardSideFan.spoke_injective : Function.Injective P.spoke := by
  intro i j h
  rcases edge_eq_iff.mp h with ⟨_,he⟩ | ⟨he,_⟩
  · exact P.label.injective he
  · exact (P.free_ne_hub j he.symm).elim

theorem ForwardSideFan.incoming_injective : Function.Injective P.incoming := by
  intro i j h
  rcases edge_eq_iff.mp h with ⟨_,he⟩ | ⟨h₁,h₂⟩
  · exact P.label.injective he
  · by_cases hi : i=0
    · exact (P.free_ne_left j (by simpa [ForwardSideFan.predecessor,hi] using h₁.symm)).elim
    · by_cases hj : j=0
      · exact (P.free_ne_left i (by simpa [ForwardSideFan.predecessor,hj] using h₂)).elim
      · have h' := congrArg Fin.val (P.label.injective
          (by simpa only [ForwardSideFan.predecessor,ite_eq_right hi] using h₁))
        have h'' := congrArg Fin.val (P.label.injective
          (by simpa only [ForwardSideFan.predecessor,ite_eq_right hj] using h₂))
        change (fanPrevious i).1 = j.1 at h'
        change i.1 = (fanPrevious j).1 at h''
        have hip : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        simp only [fanPrevious] at h' h''
        omega

theorem ForwardSideFan.spoke_ne_incoming (i j : Fin (k+1)) : P.spoke i ≠ P.incoming j := by
  intro he
  rcases edge_eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
  · exact P.predecessor_ne_hub j h.symm
  · exact P.free_ne_hub j h.symm

theorem ForwardSideFan.spoke_ne_final (i : Fin (k+1)) : P.spoke i ≠ P.final := by
  intro he
  rcases edge_eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩
  · exact P.free_ne_right i h
  · exact P.hub_ne_right h

theorem ForwardSideFan.incoming_ne_final (i : Fin (k+1)) : P.incoming i ≠ P.final := by
  intro he
  rcases edge_eq_iff.mp he with ⟨_,h⟩|⟨h,_⟩
  · exact P.free_ne_right i h
  · exact P.predecessor_ne_right i h

theorem ForwardSideFan.card_edges : P.edges.card = 2*(k+1)+1 := by
  classical
  have hDis : Disjoint (Finset.univ.image P.spoke) (Finset.univ.image P.incoming) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,h'⟩ := Finset.mem_image.mp hf
    exact P.spoke_ne_incoming i j (h.trans h'.symm)
  have hF : Disjoint (Finset.univ.image P.spoke ∪ Finset.univ.image P.incoming) {P.final} := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain rfl := Finset.mem_singleton.mp hf
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact P.spoke_ne_final i hi
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact P.incoming_ne_final i hi
  unfold ForwardSideFan.edges
  rw [Finset.card_union_of_disjoint hF,Finset.card_union_of_disjoint hDis,
    Finset.card_image_of_injective _ P.spoke_injective,
    Finset.card_image_of_injective _ P.incoming_injective]
  simp
  omega

theorem ForwardSideFan.card_subEdges_le (A : Finset (Fin (k+1))) :
    (P.subEdges A).card ≤ fanSideSlots A := by
  classical
  let R : Finset Edge := if Fin.last k ∈ A then {P.final} else ∅
  have hS : P.subEdges A ⊆ A.image P.spoke ∪ (fanIncomingSlots A).image P.incoming ∪ R := by
    intro e he
    obtain ⟨hEdge,hEnds⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_union.mp hEdge with h | h
    · rcases Finset.mem_union.mp h with hs | hi
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
        have hA : i ∈ A := P.label_mem_vertices.mp ((edge_endpoints_mem _).mp hEnds).2
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
        have h := (edge_endpoints_mem _).mp hEnds
        have hA : i ∈ A := P.label_mem_vertices.mp h.2
        have hp : i ∈ fanIncomingSlots A := by
          apply Finset.mem_filter.mpr
          refine ⟨hA,?_⟩
          by_cases h0 : i=0
          · exact Or.inl h0
          · exact Or.inr (P.label_mem_vertices.mp
              (by simpa only [ForwardSideFan.predecessor,ite_eq_right h0] using h.1))
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · obtain rfl := Finset.mem_singleton.mp h
      have hA : Fin.last k ∈ A := P.label_mem_vertices.mp ((edge_endpoints_mem _).mp hEnds).1
      exact Finset.mem_union_right _ (by simp [R,hA])
  have hR : R.card = if Fin.last k ∈ A then 1 else 0 := by unfold R; split <;> simp
  exact (Finset.card_le_card hS).trans ((Finset.card_union_le _ _).trans (by
    unfold fanSideSlots
    have h₁ := Finset.card_union_le (A.image P.spoke) ((fanIncomingSlots A).image P.incoming)
    have h₂ := Finset.card_image_le (s:=A) (f:=P.spoke)
    have h₃ := Finset.card_image_le (s:=fanIncomingSlots A) (f:=P.incoming)
    omega))

theorem ForwardSideFan.strict_balance (A : Finset (Fin (k+1))) (hne : A.Nonempty)
    (hproper : A ≠ Finset.univ) :
    (P.subEdges A).card*(k+1) < P.edges.card*A.card := by
  have h₁ := Nat.mul_le_mul_right (k+1) ((P.card_subEdges_le A).trans (fan_side_slots_proper A hproper))
  rw [P.card_edges]
  have hA : 0 < A.card := Finset.card_pos.mpr hne
  nlinarith only [h₁,hA]

end JSP960.BookPrivateCavity

