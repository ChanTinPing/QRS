module

public import Response.Zigzag.Options
public import Mathlib.Data.Finset.Sigma
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b s : ℕ}

def apart (T : Finset (Label n b)) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint i.val j.val

def mats (n b s : ℕ) :=
  (powersetCard s (univ : Finset (Label n b))).filter apart

theorem mem_mats {T : Finset (Label n b)} :
    T ∈ mats n b s ↔ T.card = s ∧ apart T := by simp only [mats,mem_filter,mem_powersetCard,subset_univ,true_and]

theorem covered {T : Finset (Label n b)} (h : apart T) :
    (used T).card = T.card * b := by
  rw [used,card_biUnion]
  · have he (i : Label n b) : i.val.card = b := (mem_powersetCard.mp i.property).2
    simp [he]
  exact fun i hi j hj hne => h i hi j hj hne

theorem apart.sub {T U : Finset (Label n b)} (h : apart T) (he : U ⊆ T) : apart U :=
  fun i hi j hj => h i (he hi) j (he hj)

theorem mats_step (n b s : ℕ) :
    (mats n b (s+1)).card * (s+1) ≤ (mats n b s).card * (n-s*b).choose b := by
  let R := (mats n b (s+1)).sigma fun T => T
  let L := (mats n b s).sigma fun T => fresh (used T) b
  have hr : R.card = (mats n b (s+1)).card * (s+1) := by
    rw [← smul_eq_mul,← sum_const]
    unfold R
    rw [card_sigma]
    exact sum_congr rfl fun _ h => (mem_mats.mp h).1
  have hl : L.card = (mats n b s).card * (n-s*b).choose b := by
    rw [← smul_eq_mul,← sum_const]
    unfold L
    rw [card_sigma]
    apply sum_congr rfl
    intro T h
    obtain ⟨he,ha⟩ := mem_mats.mp h
    rw [num_fresh,covered ha,he]
  rw [← hr,← hl]
  apply card_le_card_of_injOn (fun x => ⟨x.1.erase x.2,x.2⟩)
  · rintro ⟨T,i⟩ h
    obtain ⟨hT,hi⟩ := mem_sigma.mp h
    obtain ⟨he,ha⟩ := mem_mats.mp hT
    refine mem_sigma.mpr ⟨mem_mats.mpr ⟨?_,ha.sub (erase_subset i T)⟩,?_⟩
    · rw [card_erase_of_mem hi,he]; simp
    apply mem_filter.mpr
    refine ⟨mem_univ _,disjoint_left.mpr ?_⟩
    intro v hv h'
    obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (ha i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm) hv hv'
  rintro ⟨T,i⟩ ht ⟨U,j⟩ hu he
  obtain ⟨h1,h2⟩ := Sigma.mk.inj he
  have hj : i = j := eq_of_heq h2
  subst j
  have hT : i ∈ T := (mem_sigma.mp ht).2
  have hU : i ∈ U := (mem_sigma.mp hu).2
  have htu : T = U := by rw [← insert_erase hT,h1,insert_erase hU]
  rw [htu]
end Response.Zigzag
