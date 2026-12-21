module

public import ZigzagTransStars
@[expose] public section

/-! Thin families of forced cap classes. Each recorded extension
has exactly c remaining pairs, and two distinct recorded extensions
from the same class cannot be neighbors. -/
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

structure Pack (U : Finset (Block n)) (F : ER.Edges n) (c : ℕ) : Prop where
  large : 3 ≤ c
  size : ∀ D ∈ U, D.card = c
  forced : ∀ D ∈ U, inside D ⊆ F
  thin : ∀ D ∈ U, ∀ D' ∈ U, D ≠ D' → (D ∩ D').card ≤ 1
  degree : ∀ x, (U.filter (fun D => x ∈ D)).card ≤ 2

def clear (E : ER.Edges n) (D : Block n) (x : Fin n) :=
  x ∉ D ∧ Disjoint (inside (insert x D) \ inside D) E

def stars (U : Finset (Block n)) (E : ER.Edges n) (c : ℕ) :=
  univ.filter (fun s : Label n (c+1) => ∃ D ∈ U, ∃ x, clear E D x ∧ s.val = insert x D)

theorem card_insert_choose {D : Block n} {x : Fin n} (hx : x ∉ D) :
    (inside (insert x D) \ inside D).card = D.card := by
  rw [card_sdiff_of_subset (Cover.mono_inside (subset_insert _ _)),
    inside_size,inside_size,card_insert_of_notMem hx,Nat.choose_succ_succ]
  simp

theorem req_star (h : Pack U F c) (he : F ⊆ E)
    (hd : D ∈ U) (hx : clear E D x) (hs : s.val = insert x D) :
    req E s = inside (insert x D) \ inside D := by
  unfold req
  rw [hs]
  apply Subset.antisymm (sdiff_subset_sdiff_right _ ((h.forced D hd).trans he))
  exact fun _ hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,disjoint_left.mp hx.2 hy⟩

theorem req_size (h : Pack U F c) (he : F ⊆ E) (hs : s ∈ stars U E c) :
    (req E s).card = c := by
  obtain ⟨_,D,hd,x,hx,e⟩ := mem_filter.mp hs
  rw [req_star h he hd hx e,card_insert_choose hx.1,h.size D hd]

theorem star_edge {e : Pair n} (he : e ∈ inside (insert x D) \ inside D) :
    (e.1 = x ∧ e.2 ∈ D) ∨ (e.2 = x ∧ e.1 ∈ D) := by
  obtain ⟨a,u⟩ := mem_sdiff.mp he
  obtain ⟨a,p⟩ := mem_filter.mp a
  obtain ⟨a,b⟩ := mem_product.mp a
  rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
  · exact (p.ne (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  exact (u (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,p⟩)).elim

theorem common_star (hx : x ∉ D) (hv : x ∈ l.val) :
    ((inside (insert x D) \ inside D) ∩ req E l).card ≤ (D ∩ l.val).card := by
  rw [← card_insert_choose (x := x) (D := D ∩ l.val) (fun h => hx (mem_inter.mp h).1)]
  apply card_le_card
  intro e he
  obtain ⟨h,h'⟩ := mem_inter.mp he
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨?_,fun he => hb (Cover.mono_inside inter_subset_left he)⟩
  have eq : insert x (D ∩ l.val) = insert x D ∩ l.val := by
    ext y
    by_cases hy : y = x
    · simp [hy,hv]
    simp [hy]
  rw [eq,inside_inter]
  exact mem_inter.mpr ⟨ha,(mem_sdiff.mp h').1⟩

theorem leaf_or_center {e : Pair n} (he : e ∈ req E l) :
    e.1 ∈ l.val ∧ e.2 ∈ l.val := mem_product.mp (mem_filter.mp (mem_sdiff.mp he).1).1
#print axioms common_star

end Response.Zigzag.Replica.FibreRepair.Transition
end
