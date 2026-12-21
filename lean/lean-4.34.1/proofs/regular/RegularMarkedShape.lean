module

public import RegularPack
public import RegularDisjointCount
@[expose] public section

/-! Distinct marks can be attached to a single circuit length. Selections
with repeated circuits are ruled out by the marks, not by their sizes. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {d n : ℕ}

abbrev Item (I : Type) (n d : ℕ) := Σ _ : I, Pins (socket n d)

def items (A : Families I n d) : Finset (Item I n d) := univ.sigma A

def apart (A : Families I n d) : Prop :=
  (items A : Set (Item I n d)).PairwiseDisjoint fun a => vertices a.2

omit [DecidableEq I] in
theorem mem_items {A : Families I n d} {a : Item I n d} :
    a ∈ items A ↔ a.2 ∈ A a.1 := by simp [items]

omit [DecidableEq I] in
theorem item_union (A : Families I n d) :
    (items A).biUnion (fun a => a.2) = bundle A := by
  ext e
  simp only [mem_biUnion,mem_items,bundle,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,P⟩,hp,he⟩
    exact ⟨i,P,hp,he⟩
  · rintro ⟨i,P,hp,he⟩
    exact ⟨⟨i,P⟩,hp,he⟩

omit [DecidableEq I] in
theorem item_vertices (A : Families I n d) :
    (items A).biUnion (fun a => vertices a.2) = vertices (bundle A) := by
  rw [← item_union]
  ext v
  simp only [vertices,mem_biUnion,mem_union,mem_image]
  grind

omit [DecidableEq I] in
theorem item_sum (A : Families I n d) (L k : I → ℕ)
    (hc : ∀ i, ∀ P ∈ A i, P.card = L i) (hk : ∀ i, (A i).card = k i) :
    ∑ a ∈ items A, a.2.card = totalSize L k := by
  rw [items,sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (fun P hp => hc i P hp),sum_const,smul_eq_mul,hk,mul_comm]

private theorem disjoint_of_card {α β : Type} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (h : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    (s : Set α).PairwiseDisjoint f := by
  have eq : (s.sigma f).image (fun a => a.2) = s.biUnion f := by
    ext x
    simp [Sigma.exists,mem_biUnion]
  have inj := card_image_iff.mp
    (show ((s.sigma f).image (fun a => a.2)).card = (s.sigma f).card by rw [eq,h,card_sigma])
  intro i hi j hj ne
  exact disjoint_left.mpr fun x hx hy => ne (congrArg Sigma.fst (inj
    (show (⟨i,x⟩ : Σ _ : α, β) ∈ s.sigma f from mem_sigma.mpr ⟨hi,hx⟩)
    (show (⟨j,x⟩ : Σ _ : α, β) ∈ s.sigma f from mem_sigma.mpr ⟨hj,hy⟩) rfl))

variable {A C : Families I n d} {L k : I → ℕ}

omit [DecidableEq I] in
theorem size_bounds (hc : ∀ i, ∀ P ∈ A i, Circuit P ∧ P.card = L i)
    (hk : ∀ i, (A i).card = k i) :
    (vertices (bundle A)).card ≤ (bundle A).card ∧ (bundle A).card ≤ totalSize L k := by
  constructor
  · rw [← flatten]
    apply circuit_excess
    intro P hP
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hP
    exact (hc i P hi).1
  · rw [← item_union]
    exact card_biUnion_le.trans_eq (item_sum A L k (fun i P h => (hc i P h).2) hk)

theorem maximal_apart (hc : ∀ i, ∀ P ∈ C i, Circuit P ∧ P.card = L i)
    (h : A ∈ maximal C L k) :
    apart A ∧ (bundle A).card = totalSize L k := by
  obtain ⟨hs,hv⟩ := mem_filter.mp h
  have hm i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)
  have ha i P (hP : P ∈ A i) := hc i P ((hm i).1 hP)
  have b := size_bounds ha (k:=k) (fun i => (hm i).2)
  refine ⟨disjoint_of_card _ _ ?_,le_antisymm b.2 (hv ▸ b.1)⟩
  rw [item_vertices,hv,← item_sum A L k (fun i P h => (ha i P h).2) (fun i => (hm i).2)]
  exact sum_congr rfl fun a hm => (ha a.1 a.2 (mem_items.mp hm)).1.balanced.symm

theorem excess (hc : ∀ i, ∀ P ∈ C i, Circuit P ∧ P.card = L i)
    (hs : A ∈ Fintype.piFinset (fun i => (C i).powersetCard (k i)))
    (hn : A ∉ maximal C L k)
    (unique : ∀ i j P, P ∈ A i → P ∈ A j → i = j) :
    (vertices (bundle A)).card < (bundle A).card ∧ (bundle A).card ≤ totalSize L k := by
  have hm i := mem_powersetCard.mp (Fintype.mem_piFinset.mp hs i)
  have ha i P (hP : P ∈ A i) := hc i P ((hm i).1 hP)
  have b := size_bounds ha (k:=k) (fun i => (hm i).2)
  refine ⟨lt_of_not_ge fun h => ?_,b.2⟩
  have hd : (univ.biUnion A : Set (Pins (socket n d))).PairwiseDisjoint vertices := by
    refine circuit_disjoint _ ?_ ?_
    · intro P hP
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hP
      exact (ha i P hi).1
    · simpa only [flatten] using h
  have dis : (items A : Set (Item I n d)).PairwiseDisjoint fun a => vertices a.2 := by
    rintro ⟨i,P⟩ hi ⟨j,Q⟩ hj ne
    have hp : P ∈ A i := mem_items.mp hi
    have hq : Q ∈ A j := mem_items.mp hj
    refine hd (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩) (mem_biUnion.mpr ⟨j,mem_univ _,hq⟩) ?_
    rintro rfl
    have := unique i j P hp hq
    subst j
    exact ne rfl
  apply hn
  refine mem_filter.mpr ⟨hs,?_⟩
  rw [← item_vertices,card_biUnion dis,← item_sum A L k (fun i P h => (ha i P h).2)
    (fun i => (hm i).2)]
  exact sum_congr rfl fun a hm => (ha a.1 a.2 (mem_items.mp hm)).1.balanced

end Response.Regular.PairingLimit.Marked
