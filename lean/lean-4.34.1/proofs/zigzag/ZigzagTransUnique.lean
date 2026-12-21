module

public import ZigzagTransCenters
@[expose] public section

/-! An extension has a unique representation by its center and
retained class. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {D : Block n} {x : Fin n}
  {s l : Label n (c+1)}

theorem thin_overlap (h : Pack U F c) {D' : Block n}
    (hd : D ∈ U) (hd' : D' ∈ U) (ne : D ≠ D') (x : Fin n) :
    (D ∩ insert x D').card ≤ 2 := by
  have sub : D ∩ insert x D' ⊆ insert x (D ∩ D') := by
    intro y hy
    obtain ⟨hy,hx⟩ := mem_inter.mp hy
    exact mem_insert.mpr ((mem_insert.mp hx).imp_right fun h' => mem_inter.mpr ⟨hy,h'⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (h.thin D hd D' hd' ne) 1))

theorem unique (h : Pack U F c) {D' : Block n} {y : Fin n}
    (hd : D ∈ U) (hd' : D' ∈ U) (hx : x ∉ D) (eq : insert x D = insert y D') :
    D = D' ∧ x = y := by
  have a : D = D' := by
    by_contra ne
    have p := thin_overlap h hd hd' ne y
    rw [← eq,inter_eq_left.mpr (subset_insert x D),h.size D hd] at p
    exact (by have := h.large; omega)
  subst D'
  exact ⟨rfl,(mem_insert.mp (eq ▸ mem_insert_self x D : x ∈ insert y D)).resolve_right hx⟩

theorem star_count (h : Pack U F c) (E : ER.Edges n) :
    (stars U E c).card = (eligible U E).card := by
  have e : (stars U E c).image Subtype.val = (eligible U E).image extend := by
    ext A
    constructor
    · intro ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      obtain ⟨_,D,hd,x,hx,es⟩ := mem_filter.mp hs
      exact mem_image.mpr ⟨(D,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨hd,mem_univ _⟩,hx⟩,es.symm⟩
    intro ha
    obtain ⟨⟨D,x⟩,hx,rfl⟩ := mem_image.mp ha
    have hd := (mem_product.mp (mem_filter.mp hx).1).1
    have hc : clear E D x := (mem_filter.mp hx).2
    have hv : insert x D ∈ (univ : Block n).powersetCard (c+1) :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem hc.1,h.size D hd]⟩
    exact mem_image.mpr ⟨⟨insert x D,hv⟩,mem_filter.mpr ⟨mem_univ _,D,hd,x,hc,rfl⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,e]
  apply card_image_of_injOn
  rintro ⟨D,x⟩ hx ⟨D',y⟩ hy eq
  obtain ⟨h₁,h₂⟩ := unique h (mem_product.mp (mem_filter.mp hx).1).1
    (mem_product.mp (mem_filter.mp hy).1).1 (mem_filter.mp hx).2.1 eq
  exact Prod.ext h₁ h₂
#print axioms star_count

end Response.Zigzag.Replica.FibreRepair.Transition
end
