module

public import ZigzagTransCatalogue
@[expose] public section

/-! Embed the two endpoints of every selected mark into its
prescribed ordered pair of slots. Distinct marks occupy distinct
classes, so no column has more than two fixed points. -/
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

def plans (H : ER.Edges n) (P : Finset (Block n)) (R : ℕ) :=
  (catalogue H P).powerset.filter (allowed (incompatible H P) R)

theorem permitted (a : A ∈ plans H P R) {i : Claim n} (hi : i ∈ A) :
    i.1 ∈ H ∧ i.2.1 ∈ P ∧ i.2.2.1 ∈ i.2.1 ∧ i.2.2.2 ∈ i.2.1 ∧ i.2.2.1 ≠ i.2.2.2 :=
  (mem_product.mp (mem_powerset.mp (mem_filter.mp a).1 hi)).imp_right in_slots.mp

theorem permits (a : A ∈ plans H P R) {i j : Claim n} (hi : i ∈ A) (hj : j ∈ A) (ne : j ≠ i) :
    Disjoint (ends i.1) (ends j.1) ∧ i.2.1 ≠ j.2.1 := by
  have h := (mem_filter.mp a).2.2 j hj i hi
  have he : i ∈ catalogue H P := mem_powerset.mp (mem_filter.mp a).1 hi
  exact ⟨Classical.byContradiction fun h' => h (mem_filter.mpr ⟨he,ne,Or.inl h'⟩),
    fun e => h (mem_filter.mpr ⟨he,ne,Or.inr e⟩)⟩

def pick (e : Pair n) (j : Bool) := if j then e.1 else e.2

def src (A : Finset (Claim n)) (z : A × Bool) := pick z.1.val.1 z.2
def dst (A : Finset (Claim n)) (z : A × Bool) := pick z.1.val.2.2 z.2

theorem src_end (z : A × Bool) : src A z ∈ ends z.1.val.1 := by
  simp only [src,pick,ends]
  split <;> simp

theorem dst_block (a : A ∈ plans H P R) (z : A × Bool) : dst A z ∈ z.1.val.2.1 := by
  have h := (permitted a z.1.property).2.2
  unfold dst pick
  split
  · exact h.1
  exact h.2.1

theorem pick_inj {e : Pair n} (h : e.1 ≠ e.2) : Function.Injective (pick e) := by
  intro i j
  cases i <;> cases j <;> simp [pick,h,h.symm]

theorem src_inj (a : A ∈ plans H P R) (hv : H ⊆ inside V) : Function.Injective (src A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  by_cases ne : j ≠ i
  · have hd := (permits a i.property j.property (fun h => ne (Subtype.ext h))).1
    exact (disjoint_left.mp hd (src_end (A := A) (i,x)) (eq.symm ▸ src_end (A := A) (j,y))).elim
  have he : j = i := not_not.mp ne
  subst j
  have he : i.val.1.1 ≠ i.val.1.2 := (mem_filter.mp (hv (permitted a i.property).1)).2.ne
  exact Prod.ext rfl (pick_inj he eq)

theorem dst_inj (a : A ∈ plans H P R) (hp : P ∈ parts V b k) : Function.Injective (dst A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  by_cases ne : j ≠ i
  · have hn := (permits a i.property j.property (fun h => ne (Subtype.ext h))).2
    have hd := (mem_filter.mp hp).2.2.2 _ (permitted a i.property).2.1 _ (permitted a j.property).2.1 hn
    exact (disjoint_left.mp hd (dst_block a (i,x)) (eq.symm ▸ dst_block a (j,y))).elim
  have he : j = i := not_not.mp ne
  subst j
  exact Prod.ext rfl (pick_inj (permitted a i.property).2.2.2.2 eq)

def occupied (A : Finset (Claim n)) := univ.image (src A)

theorem occupied_size (a : A ∈ plans H P R) (hv : H ⊆ inside V) :
    (occupied A).card = 2*A.card := by
  rw [occupied,card_image_of_injective _ (src_inj a hv),card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,mul_comm]

theorem occupied_sub (a : A ∈ plans H P R) (hv : H ⊆ inside V) : occupied A ⊆ V := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact end_sub (hv (permitted a z.1.property).1) (src_end z)
#print axioms occupied_size

end Response.Zigzag.Replica.FibreRepair.Transition
end
