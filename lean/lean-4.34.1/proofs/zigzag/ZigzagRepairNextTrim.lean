module

public import ZigzagRepairNextDeck
@[expose] public section

/-! A large intersection between retained labels forces an
intersection in the forbidden middle range between two b-sets. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {G : Graph n} {A B : Block n}

def Isolated (G : Graph n) (b : ℕ) :=
  ∀ s ∈ seen G b, ∀ t ∈ seen G b, 3 ≤ (s.val ∩ t.val).card → b ≤ (s.val ∩ t.val).card+1

theorem trim (hb : 5 ≤ b) (ha : A.card = b+1) (lo : 3 ≤ (A ∩ B).card) :
    ∃ T ⊆ A, T.card = b ∧ (T ∩ B).card = max 3 ((A ∩ B).card-1) := by
  rcases lo.eq_or_lt with e|e
  · have c := card_sdiff_add_card_inter A B
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    have u : A.erase x ∩ B = A ∩ B := by
      ext z
      simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun hx => q (hx ▸ h.2),h.1⟩,h.2⟩⟩
    exact ⟨A.erase x,erase_subset _ _,by rw [card_erase_of_mem p]; omega,by rw [u]; omega⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  have u : A.erase x ∩ B = (A ∩ B).erase x := by
    ext z
    simp only [mem_inter,mem_erase,and_assoc]
  exact ⟨A.erase x,erase_subset _ _,by rw [card_erase_of_mem (mem_inter.mp hx).1]; omega,
    by rw [u,card_erase_of_mem hx]; omega⟩

theorem part_seen {a : ℕ} {s : Label n a} (h : s ∈ seen G a)
    (sub : A ⊆ s.val) (card : A.card = b) :
    (⟨A,mem_powersetCard.mpr ⟨subset_univ _,card⟩⟩ : Label n b) ∈ seen G b := by
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.mono_right ?_⟩
  exact fun _ hx => mem_filter.mpr ⟨product_subset_product sub sub (mem_filter.mp hx).1,
    (mem_filter.mp hx).2⟩

theorem Isolated.robust (h : Isolated G b) {s t : Label n b}
    (p : s ∈ Large.robust G b) (q : t ∈ seen G b) (small : (s.val ∩ t.val).card < b) :
    (s.val ∩ t.val).card ≤ 2 := by
  by_contra! bad
  have a := h s (mem_filter.mp p).1 t q bad
  have x : t ∈ seen G b ∩ slice s (b-1) := mem_inter.mpr
    ⟨q,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  rw [(mem_filter.mp p).2] at x
  exact notMem_empty _ x

theorem Isolated.mixed (h : Isolated G b) (hb : 5 ≤ b)
    {s : Label n b} {t : Label n (b+1)}
    (p : s ∈ Large.robust G b) (q : t ∈ seen G (b+1)) :
    (s.val ∩ t.val).card ≤ 2 := by
  rw [inter_comm]
  by_contra! bad
  obtain ⟨A,sub,sz,e⟩ := trim hb (label_size t) bad
  have u := h.robust p (part_seen q sub sz)
  change (s.val ∩ A).card < b → (s.val ∩ A).card ≤ 2 at u
  rw [inter_comm,e] at u
  have a := (card_le_card (inter_subset_right (s₁:=t.val) (s₂:=s.val))).trans_eq (label_size s)
  omega

theorem Isolated.clean (h : Isolated G b) (hb : 5 ≤ b)
    (p : A ∈ listed G b) (q : B ∈ listed G b) (ne : A ≠ B) :
    (A ∩ B).card ≤ 2 := by
  rcases mem_union.mp p with a|a <;> rcases mem_union.mp q with c|c <;>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a <;> obtain ⟨j,hj,rfl⟩ := mem_image.mp c
  · refine h.robust hi (mem_filter.mp hj).1 ?_
    by_contra! e
    have x := eq_of_subset_of_card_le inter_subset_left ((label_size i).le.trans e)
    have y := eq_of_subset_of_card_le inter_subset_right ((label_size j).le.trans e)
    exact ne (x.symm.trans y)
  · exact h.mixed hb hi hj
  · rw [inter_comm]; exact h.mixed hb hj hi
  by_contra! bad
  have size : (i.val ∩ j.val).card ≤ b := by
    by_contra! e
    have x := eq_of_subset_of_card_le inter_subset_left ((label_size i).le.trans e)
    have y := eq_of_subset_of_card_le inter_subset_right ((label_size j).le.trans e)
    exact ne (x.symm.trans y)
  obtain ⟨U,u,us,ue⟩ := trim hb (label_size i) bad
  rw [inter_comm] at ue
  obtain ⟨V,v,vs,ve⟩ := trim (B:=U) hb (label_size j) (by omega)
  have r := h _ (part_seen hj v vs) _ (part_seen hi u us)
  change 3 ≤ (V ∩ U).card → b ≤ (V ∩ U).card+1 at r
  omega

#print axioms Isolated.clean
end Distance

end Response.Zigzag.Replica.FibreRepair
