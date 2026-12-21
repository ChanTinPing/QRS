module

public import BookJointSurvivalCappedChecks
@[expose] public section

/-! The cap marks only the old endpoints of selected new extras, and the
actual pivot when ordinary. It does not carry any unselected extra into
the witness dictionary. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

def otherAt (z : ℕ) (e : Edge) : ℕ :=
  if e.1 = z then e.2 else e.1

theorem fresh_extra_encoded_as_star {z : ℕ} {e : Edge} (hC : e.1 < e.2)
    (h : e.1 = z ∨ e.2 = z) :
    edge z (otherAt z e) = e ∧ otherAt z e ≠ z := by
  by_cases hh : e.1 = z
  · rw [otherAt,ite_eq_left hh]
    have hZ : z < e.2 := hh ▸ hC
    exact ⟨(edge_of_le hZ.le).trans (Prod.ext hh.symm rfl),hZ.ne'⟩
  · rw [otherAt,ite_eq_right hh]
    have hZ := h.resolve_left hh
    exact ⟨(edge_comm z e.1).trans ((edge_of_le (hZ ▸ hC.le)).trans (Prod.ext rfl hZ.symm)),hh⟩

noncomputable def BirthLog.cappedExtraMarks {m : ℕ} (L : BirthLog m)
    (z : ℕ) (new : Finset Edge) (p : Edge) : Finset Edge := by
  classical
  exact ((new.image (otherAt z)).biUnion (fun v => (L.backSlots v).image (edge v))) ∪
    ({p} ∩ L.ordinary)

theorem BirthLog.cappedExtraMarks_card {m : ℕ} (L : BirthLog m)
    (z : ℕ) (new : Finset Edge) (p : Edge) :
    (L.cappedExtraMarks z new p).card ≤ 2*new.card+1 := by
  classical
  have hL : ((new.image (otherAt z)).biUnion (fun v => (L.backSlots v).image (edge v))).card
      ≤ 2*new.card := by
    calc
      _ ≤ ∑ v ∈ new.image (otherAt z), ((L.backSlots v).image (edge v)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ new.image (otherAt z), 2 := Finset.sum_le_sum (fun v _ =>
        Finset.card_image_le.trans (L.backSlots_card v))
      _ = 2*(new.image (otherAt z)).card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ Finset.card_image_le
  have hR : ({p} ∩ L.ordinary : Finset Edge).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton _)
  exact (Finset.card_union_le ..).trans (Nat.add_le_add hL hR)

theorem BirthLog.cappedExtraMarks_ordinary {m : ℕ} (L : BirthLog m)
    (z : ℕ) (new : Finset Edge) (p : Edge) :
    L.cappedExtraMarks z new p ⊆ L.ordinary := by
  classical
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p,hp,hEq⟩ := Finset.mem_image.mp he
    by_cases h : ∃ i, L.label i = v
    · obtain ⟨i,rfl⟩ := h
      rw [L.backSlots_at_birth] at hp
      rcases (show p = L.parent i false ∨ p = L.parent i true by simpa using hp) with rfl | rfl
      · exact hEq ▸ L.bornEdge_ordinary i false
      · exact hEq ▸ L.bornEdge_ordinary i true
    · simp [BirthLog.backSlots,h] at hp
  · exact (Finset.mem_inter.mp he).2

theorem BirthLog.ordinary_mark_retained {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) {e : Edge} (he : e ∈ M) (hO : e ∈ L.ordinary) :
    e ∈ L.asResourceForest.retain M := by
  classical
  exact Finset.mem_filter.mpr ⟨L.ordinaryWithin hO,e,he,Relation.ReflTransGen.refl⟩

theorem BirthLog.enrolled_marked_label_in_dictionary {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) {v : ℕ} (hv : v ∈ L.enrolled)
    (hM : ∀ p ∈ L.backSlots v, edge v p ∈ M) :
    v ∈ L.initial ∪ ((L.retainedBirths M).image L.label) := by
  classical
  rcases Finset.mem_union.mp hv with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,false,?_⟩,rfl⟩
    exact L.ordinary_mark_retained M (hM _ (by rw [L.backSlots_at_birth]; simp))
      (L.bornEdge_ordinary i false)

theorem BirthLog.capped_old_endpoints_in_dictionary {m : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (z : ℕ) (new : Finset Edge) (p : Edge)
    (hEnr : ∀ e ∈ new, otherAt z e ∈ L.enrolled) :
    let M := L.repairMarks offers ∪ L.cappedExtraMarks z new p
    ∀ e ∈ new, otherAt z e ∈ L.initial ∪ ((L.retainedBirths M).image L.label) := by
  classical
  intro M e he
  apply L.enrolled_marked_label_in_dictionary M (hEnr e he)
  intro w hw
  apply Finset.mem_union_right
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨otherAt z e,Finset.mem_image_of_mem _ he,Finset.mem_image_of_mem _ hw⟩

theorem BirthLog.capped_pivot_on_scaffold {m : ℕ} (L : BirthLog m) (offers : Finset Offer)
    (z : ℕ) (new : Finset Edge) (p : Edge) (hp : p ∈ within L.enrolled L.host) :
    let M := L.repairMarks offers ∪ L.cappedExtraMarks z new p
    p ∈ L.scaffold (L.retainedBirths M) L.extra := by
  classical
  intro M
  rw [← L.enrolled_partition] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hs | hB
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    · obtain ⟨⟨i,b⟩,_,hEq⟩ := Finset.mem_image.mp hB
      change L.bornEdge i b = p at hEq
      have hpM : p ∈ M := Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,Finset.mem_union_right _ hB⟩))
      have hpR := L.ordinary_mark_retained M hpM (Finset.mem_union_right _ hB)
      have hi : i ∈ L.retainedBirths M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hEq.symm ▸ hpR⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i,b),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,hEq⟩))
  · exact Finset.mem_union_right _ hp

end JSP960.BookJointSurvival
