module

public import BookPrivateCavitySameMStaticPositiveT4FreeFibre
public import BookPrivateCavitySameMStaticPositiveT4Physical
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants Reservoir
open scoped BigOperators Topology
noncomputable section

def t4BookTemplate (r : ℕ) : Finset ((Bool⊕Fin r) × (Bool⊕Fin r)) :=
  univ.image (fun p : Bool × Fin r=>((.inl p.1 : Bool⊕Fin r),.inr p.2))

def t4BookRank {r : ℕ} : Bool⊕Fin r→ℕ := Sum.elim (fun _=>0) (fun _=>1)

theorem t4_book_template_rank (r : ℕ) :
    ∀ a∈t4BookTemplate r,t4BookRank a.1<t4BookRank a.2 := by
  intro a ha
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  change 0<1
  decide

theorem t4_book_template_card (r : ℕ) : (t4BookTemplate r).card=2*r := by
  unfold t4BookTemplate
  rw [card_image_of_injective]
  · simp
  · intro a b h
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))

theorem t4_book_template_triangle_free (r : ℕ) :
    ∀ x y z : Bool⊕Fin r,x≠y → y≠z → x≠z →
      t4UnderlyingAdj (t4BookTemplate r) x y → t4UnderlyingAdj (t4BookTemplate r) y z →
        ¬t4UnderlyingAdj (t4BookTemplate r) x z := by
  intro x y z _ _ _
  cases x <;> cases y <;> cases z <;>
    simp [t4UnderlyingAdj,t4BookTemplate]

abbrev t4BookHostSeed {r n : ℕ} (f : (Bool⊕Fin r) ↪ Fin n) := t4PhysicalEdges f (t4BookTemplate r)

theorem t4_book_seed_card {r n : ℕ} (f : (Bool⊕Fin r) ↪ Fin n) :
    (t4BookHostSeed f).card=2*r :=
  (t4PhysicalEdges_card f _ t4BookRank (t4_book_template_rank r)).trans (t4_book_template_card r)

theorem t4_book_seed_image {r n : ℕ} (f : (Bool⊕Fin r) ↪ Fin n) :
    t4BookHostSeed f = univ.image (fun p : Bool × Fin r=>edge (f (.inl p.1)).val (f (.inr p.2)).val) := by
  unfold t4BookHostSeed t4PhysicalEdges t4BookTemplate
  rw [image_image]
  rfl

theorem t4_book_pair_overlap_card {r n : ℕ} (c : @ExactPositiveOverlapChart (Bool⊕Fin r) (Bool⊕Fin r))
    (p : ExactPositiveOverlapCell (V:=Fin n) c) :
    (t4BookHostSeed p.1.1.1 ∩ t4BookHostSeed p.1.1.2).card ≤2*(c.1.card-1) := by
  classical
  let f := p.1.1.1
  let g := p.1.1.2
  let S := c.1
  let leaf := (univ : Finset (Fin r)).filter fun i=>Sum.inr i∈S
  let res := ((univ : Finset Bool) ×ˢ leaf).image
    (fun q=>edge (g (.inl q.1)).val (g (.inr q.2)).val)
  have hMap (e : Edge) (he : e∈t4BookHostSeed f ∩ t4BookHostSeed g) :
      ∃ (b : Bool) (i : Fin r), Sum.inl b∈S ∧ Sum.inr i∈S ∧
        edge (g (.inl b)).val (g (.inr i)).val=e := by
    obtain ⟨hf,hg⟩ := mem_inter.mp he
    rw [t4_book_seed_image] at hg
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hg
    obtain ⟨x,y,hx,hy,_⟩ := t4_physical_edge_preimage f (t4BookTemplate r) hf
    exact ⟨b,i,(p.2 (.inl b)).mp ⟨x,Fin.ext hx⟩,(p.2 (.inr i)).mp ⟨y,Fin.ext hy⟩,rfl⟩
  by_cases hb : ∃ b : Bool,Sum.inl b∈S
  · obtain ⟨b,hb⟩ := hb
    have hinj : Function.Injective (Sum.inr : Fin r→Bool⊕Fin r) := fun _ _=>Sum.inr.inj
    have hLeaf : leaf.map ⟨Sum.inr,hinj⟩ ⊆ S.erase (.inl b) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_erase.mpr ⟨fun h=>Sum.noConfusion h,(mem_filter.mp hi).2⟩
    have hCard := card_le_card hLeaf
    rw [card_map,card_erase_of_mem hb] at hCard
    have hSub : t4BookHostSeed f ∩ t4BookHostSeed g ⊆ res := by
      intro e he
      obtain ⟨b',i,_,hi,rfl⟩ := hMap e he
      exact mem_image.mpr ⟨(b',i),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩
    refine (card_le_card hSub).trans ?_
    refine (card_image_le (s:=(univ : Finset Bool) ×ˢ leaf)).trans ?_
    simpa using Nat.mul_le_mul_left 2 hCard
  · have hEmp : t4BookHostSeed f ∩ t4BookHostSeed g = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨b,_,hh,_,_⟩ := hMap e he
      exact hb ⟨b,hh⟩
    rw [hEmp,card_empty]
    omega

theorem t4_book_pair_disjoint_card {r n : ℕ} (f g : (Bool⊕Fin r) ↪ Fin n)
    (h : ¬(exactPositiveOverlapChart f g).1.Nonempty) :
    (t4BookHostSeed f ∪ t4BookHostSeed g).card=2*(2*r) := by
  classical
  have hd : Disjoint (t4BookHostSeed f) (t4BookHostSeed g) := by
    apply disjoint_left.mpr
    intro e hf hg
    rw [t4_book_seed_image] at hg
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp hg
    obtain ⟨x,_,hx,_,_⟩ := t4_physical_edge_preimage f (t4BookTemplate r) hf
    exact h ⟨.inl b,(exactPositiveOverlapChart_cell f g).2 _ |>.mp ⟨x,Fin.ext hx⟩⟩
  rw [card_union_of_disjoint hd,t4_book_seed_card,t4_book_seed_card]
  omega
end
end JSP960.BookPrivateCavity.SameM
