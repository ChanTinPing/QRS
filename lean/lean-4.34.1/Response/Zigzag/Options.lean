module

public import Response.Zigzag.Labels
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

def cand (n b : ℕ) := labels (fun i : Label n b => i.val)
def seen (G : Graph n) (b : ℕ) := (cand n b).live G
def used (T : Finset (Label n b)) := T.biUnion (fun i => i.val)
def fresh (U : Finset (Fin n)) (b : ℕ) :=
  univ.filter (fun i : Label n b => Disjoint i.val U)
def options (G : Graph n) (T : Finset (Label n b)) := fresh (used T) b \ seen G b

theorem num_fresh (U : Finset (Fin n)) (b : ℕ) : (fresh U b).card = (n-U.card).choose b := by
  let f : Label n b → Finset (Fin n) := Subtype.val
  have he : (fresh U b).image f = powersetCard b Uᶜ := by
    ext V
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨?_,(mem_powersetCard.mp i.property).2⟩
      intro x hx
      exact mem_compl.mpr fun hh => disjoint_left.mp (mem_filter.mp hi).2 hx hh
    rintro ⟨hV,hc⟩
    refine ⟨⟨V,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact disjoint_left.mpr fun _ hx => mem_compl.mp (hV hx)
  rw [← card_image_of_injective _ (show Function.Injective f from Subtype.val_injective),
      he,card_powersetCard,card_compl,Fintype.card_fin]

theorem seen_plant (G : Graph n) (i : Label n b) :
    insert i (seen G b) ⊆ seen (plant G i) b := by
  refine insert_subset_iff.mpr ⟨?_,(cand n b).increasing i G⟩
  exact mem_filter.mpr ⟨mem_univ _,sdiff_disjoint⟩

theorem num_options (G : Graph n) (T : Finset (Label n b)) :
    (n-(used T).card).choose b - count b G ≤ (options G T).card := by
  rw [← num_fresh]
  exact le_card_sdiff _ _
end Response.Zigzag
