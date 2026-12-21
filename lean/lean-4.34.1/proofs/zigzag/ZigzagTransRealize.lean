module

public import ZigzagTransAssign
@[expose] public section
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}
variable {A B : Finset (Claim n)} {R : ℕ}


def meets (σ : Equiv.Perm V) (A : Finset (Claim n)) := ∀ z, move σ (src A z) = dst A z

theorem realize (a : A ∈ plans H P R) (hv : H ⊆ inside V) (hp : P ∈ parts V b k) :
    ∃ τ : Equiv.Perm V, meets τ A := by
  have h (x : occupied A) : ∃ z, src A z = x.val := by
    obtain ⟨z,_,e⟩ := mem_image.mp x.property
    exact ⟨z,e⟩
  choose g hg using h
  have ginj : Function.Injective g := fun x y e =>
    Subtype.ext ((hg x).symm.trans ((congrArg _ e).trans (hg y)))
  have dsub (z : A × Bool) : dst A z ∈ V := mem_powerset.mp
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 (permitted a z.1.property).2.1)).1
    (dst_block a z)
  let f : occupied A ↪ V := ⟨fun x => ⟨dst A (g x),dsub _⟩,fun _ _ e =>
    ginj (dst_inj a hp (congrArg Subtype.val e))⟩
  have hs := occupied_sub a hv
  obtain ⟨τ,hτ⟩ := prescribed hs f
  refine ⟨τ,fun z => ?_⟩
  let x : occupied A := ⟨src A z,mem_image_of_mem _ (mem_univ _)⟩
  have e : g x = z := src_inj a hv (hg x)
  have h := congrArg (fun l : occupied A ↪ V => (l x).val) hτ
  rw [on_set _ (hs x.property)]
  exact h.trans (congrArg (dst A) e)

theorem meets_fixed (h : meets τ A) (hs : fixedSlots V (occupied A) τ σ) :
    meets σ A := fun z => (hs _ (mem_image_of_mem _ (mem_univ z))).trans (h z)

theorem two_slots (a : A ∈ plans H P R) (hp : P ∈ parts V b k) (h : meets τ A) (D : Block n)
    (hd : D ∈ P) : (occupied A ∩ D.image (move τ.symm)).card ≤ 2 := by
  let C := occupied A ∩ D.image (move τ.symm)
  have hx (x) (h' : x ∈ C) : ∃ z, src A z = x ∧ z.1.val.2.1 = D := by
    obtain ⟨ho,hi⟩ := mem_inter.mp h'
    obtain ⟨z,_,rfl⟩ := mem_image.mp ho
    have hx : dst A z ∈ D := by
      rw [← h z]
      exact (allows τ D {src A z}).mpr (singleton_subset_iff.mpr hi) _ (mem_singleton_self _)
    refine ⟨z,rfl,?_⟩
    by_contra ne
    exact disjoint_left.mp ((mem_filter.mp hp).2.2.2 _ (permitted a z.1.property).2.1 D hd ne)
      (dst_block a z) hx
  by_cases hc : C.Nonempty
  · obtain ⟨x,hx'⟩ := hc
    obtain ⟨z,_,hz⟩ := hx x hx'
    have sub : C ⊆ (univ : Finset Bool).image (fun j => src A (z.1,j)) := by
      intro y hy
      obtain ⟨q,hq,eq⟩ := hx y hy
      have id : z.1 = q.1 := by
        by_contra ne
        exact (permits a q.1.property z.1.property (fun e => ne (Subtype.ext e))).2
          (eq.trans hz.symm)
      exact mem_image.mpr ⟨q.2,mem_univ _,by rw [id]; exact hq⟩
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_bool]))
  change C.card ≤ 2
  rw [not_nonempty_iff_eq_empty.mp hc,card_empty]
  omega
#print axioms realize

end Response.Zigzag.Replica.FibreRepair.Transition
end
