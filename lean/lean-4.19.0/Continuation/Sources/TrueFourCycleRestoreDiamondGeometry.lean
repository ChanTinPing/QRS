module

public import BookPrivateCavitySameMStaticPositiveT4Physical
public import BookPrivateCavitySameMStaticExactPositiveCells
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
noncomputable section

/-- One ordered rim and its prescribed 0–2 chord. The other diagonal is not tested. -/
def restoreDiamondTemplate : Finset (Fin 4 × Fin 4) :=
  {(0,1),(1,2),(2,3),(0,3),(0,2)}

def restoreSixTemplate : Finset (Fin 4 × Fin 4) := insert (1,3) restoreDiamondTemplate

theorem restore_diamond_template_card : restoreDiamondTemplate.card = 5 := by decide

theorem restore_six_template_card : restoreSixTemplate.card = 6 := by decide

theorem restore_diamond_template_order :
    ∀ e ∈ restoreDiamondTemplate, e.1.val < e.2.val := by decide

theorem restore_six_template_order :
    ∀ e ∈ restoreSixTemplate, e.1.val < e.2.val := by decide

abbrev restoreDiamondSeed {n : ℕ} (f : Fin 4 ↪ Fin n) :=
  t4PhysicalEdges f restoreDiamondTemplate

abbrev restoreSixSeed {n : ℕ} (f : Fin 4 ↪ Fin n) :=
  t4PhysicalEdges f restoreSixTemplate

theorem restore_diamond_seed_card {n : ℕ} (f : Fin 4 ↪ Fin n) : (restoreDiamondSeed f).card = 5 :=
  (t4PhysicalEdges_card f _ Fin.val restore_diamond_template_order).trans restore_diamond_template_card

theorem restore_six_seed_card {n : ℕ} (f : Fin 4 ↪ Fin n) : (restoreSixSeed f).card = 6 :=
  (t4PhysicalEdges_card f _ Fin.val restore_six_template_order).trans restore_six_template_card

theorem restore_diamond_seed_complete {n : ℕ} (f : Fin 4 ↪ Fin n) :
    ∀ e ∈ restoreDiamondSeed f, e ∈ physicalCompleteGraph n :=
  t4PhysicalEdges_complete f _ Fin.val restore_diamond_template_order

theorem restore_six_seed_complete {n : ℕ} (f : Fin 4 ↪ Fin n) :
    ∀ e ∈ restoreSixSeed f, e ∈ physicalCompleteGraph n :=
  t4PhysicalEdges_complete f _ Fin.val restore_six_template_order

theorem restore_six_seed_exact {n : ℕ} (f : Fin 4 ↪ Fin n) :
    restoreSixSeed f = insert (edge (f 1).val (f 3).val) (restoreDiamondSeed f) := by
  unfold restoreSixSeed restoreDiamondSeed restoreSixTemplate t4PhysicalEdges
  rw [Finset.image_insert]

/-- Two sorted loopless edges supported on a set of at most two labels must be equal. -/
theorem restore_pair_of_two_labels_unique (V : Finset ℕ) (hV : V.card ≤ 2)
    {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hab : a < b) (hcd : c < d) : (a,b) = (c,d) := by
  have hAB : ({a,b} : Finset ℕ) ⊆ V := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ha
    · exact hb
  have hC : ({a,b} : Finset ℕ).card = 2 := by
    rw [card_insert_of_not_mem (by simpa only [mem_singleton] using hab.ne),card_singleton]
  rw [←hC] at hV
  have hSet := Finset.eq_of_subset_of_card_le hAB hV
  rw [←hSet] at hc hd
  simp only [mem_insert,mem_singleton] at hc hd
  rcases hc with hc|hc <;> rcases hd with hd|hd <;> subst c <;> subst d <;> first | rfl | omega

/-- All endpoints of a shared edge lie in the actual image-intersection of the two embeddings. -/
theorem restore_common_diamond_edge_labels {n : ℕ} (f g : Fin 4 ↪ Fin n)
    {e : Edge} (he : e ∈ restoreDiamondSeed f ∩ restoreDiamondSeed g) :
    e.1 < e.2 ∧
    e.1 ∈ ((univ.map f) ∩ (univ.map g)).image Fin.val ∧
    e.2 ∈ ((univ.map f) ∩ (univ.map g)).image Fin.val := by
  obtain ⟨hf,hg⟩ := mem_inter.mp he
  have hC := restore_diamond_seed_complete f e hf
  have hOrd : e.1 < e.2 := by
    rw [physicalCompleteGraph] at hC
    exact (mem_physicalCompleteEdges.mp (Finset.mem_toList.mp hC)).1
  have hE : edge e.1 e.2 = e := (edge_of_le hOrd.le).trans (Prod.eta e)
  have hF' : edge e.1 e.2 ∈ restoreDiamondSeed f := hE.symm ▸ hf
  have hG' : edge e.1 e.2 ∈ restoreDiamondSeed g := hE.symm ▸ hg
  obtain ⟨a,b,ha,hb,_⟩ := t4_physical_edge_preimage f restoreDiamondTemplate hF'
  obtain ⟨c,d,hc,hd,_⟩ := t4_physical_edge_preimage g restoreDiamondTemplate hG'
  have hAC : f a = g c := Fin.ext (ha.trans hc.symm)
  have hBD : f b = g d := Fin.ext (hb.trans hd.symm)
  exact ⟨hOrd,
    mem_image.mpr ⟨f a,mem_inter.mpr ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,
      mem_map.mpr ⟨c,mem_univ _,hAC.symm⟩⟩,ha⟩,
    mem_image.mpr ⟨f b,mem_inter.mpr ⟨mem_map.mpr ⟨b,mem_univ _,rfl⟩,
      mem_map.mpr ⟨d,mem_univ _,hBD.symm⟩⟩,hb⟩⟩

/-- Uniform coarse overlap exponent k ≤ 2 v - 1 when at least one label is shared. -/
theorem restore_diamond_overlap_bound {n : ℕ} (c : @ExactPositiveOverlapChart (Fin 4) (Fin 4))
    (p : ExactPositiveOverlapCell (V:=Fin n) c) (hc : c.1.Nonempty) :
    (restoreDiamondSeed p.1.1.1 ∩ restoreDiamondSeed p.1.1.2).card ≤ 2*c.1.card-1 := by
  classical
  let f := p.1.1.1
  let g := p.1.1.2
  let E := restoreDiamondSeed f ∩ restoreDiamondSeed g
  change E.card ≤ 2*c.1.card-1
  have h0 := Finset.Nonempty.card_pos hc
  by_cases hv : 3 ≤ c.1.card
  · have h5 : E.card ≤ 5 := (card_le_card inter_subset_left).trans_eq (restore_diamond_seed_card f)
    omega
  · let V := ((univ.map f) ∩ (univ.map g)).image Fin.val
    have hV : V.card ≤ 2 := by
      refine card_image_le.trans ?_
      change ((univ.map p.1.1.1) ∩ (univ.map p.1.1.2)).card ≤ 2
      rw [exactPositiveOverlapCell_intersection_card c p]
      omega
    have h1 : E.card ≤ 1 := by
      by_cases hE : E.Nonempty
      · obtain ⟨e,he⟩ := hE
        have hS : E ⊆ {e} := by
          intro a ha
          obtain ⟨ha1,ha2,ha3⟩ := restore_common_diamond_edge_labels f g ha
          obtain ⟨he1,he2,he3⟩ := restore_common_diamond_edge_labels f g he
          exact mem_singleton.mpr (restore_pair_of_two_labels_unique V hV ha2 ha3 he2 he3 ha1 he1)
        exact (card_le_card hS).trans_eq (card_singleton _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hE,card_empty]
        omega
    omega

theorem restore_diamond_disjoint_card {n : ℕ} (f g : Fin 4 ↪ Fin n)
    (h : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
    (restoreDiamondSeed f ∪ restoreDiamondSeed g).card = 10 := by
  classical
  have hd : Disjoint (restoreDiamondSeed f) (restoreDiamondSeed g) := by
    apply disjoint_left.mpr
    intro e hf hg
    have hMem := (restore_common_diamond_edge_labels f g (mem_inter.mpr ⟨hf,hg⟩)).2.1
    obtain ⟨w,hw,_⟩ := mem_image.mp hMem
    obtain ⟨ha,hb⟩ := mem_inter.mp hw
    obtain ⟨x,_,hx⟩ := mem_map.mp ha
    obtain ⟨y,_,hy⟩ := mem_map.mp hb
    exact h ⟨y,((exactPositiveOverlapChart_cell f g).2 y).mp ⟨x,hx.trans hy.symm⟩⟩
  rw [card_union_of_disjoint hd,restore_diamond_seed_card,restore_diamond_seed_card]

#print axioms restore_diamond_overlap_bound
#print axioms restore_diamond_disjoint_card
end
end JSP960.TrueFourCycle
