module

public import Response.Zigzag.Excess
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
variable {X : Type} [DecidableEq X] {V U : Finset X}

def move (σ : Equiv.Perm V) : Equiv.Perm X :=
  Equiv.Perm.ofSubtype (p := fun v => v ∈ V) σ

theorem on_set (σ : Equiv.Perm V) {x : X} (h : x ∈ V) : move σ x = σ ⟨x,h⟩ :=
  Equiv.Perm.ofSubtype_apply_of_mem σ h

theorem stable (σ : Equiv.Perm V) {x : X} (h : x ∈ V) : move σ x ∈ V := by
  rw [on_set σ h]
  exact (σ ⟨x,h⟩).property

theorem move_back (σ : Equiv.Perm V) (x : X) : move σ.symm (move σ x) = x := by
  by_cases h : x ∈ V
  · rw [on_set σ h,on_set σ.symm (σ ⟨x,h⟩).property]
    exact congrArg Subtype.val (σ.symm_apply_apply ⟨x,h⟩)
  unfold move
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ h,
    Equiv.Perm.ofSubtype_apply_of_not_mem σ.symm h]

theorem fixed {C : Type} [Fintype C] (f : C → Equiv.Perm V)
    (hf : Function.Injective f) (hu : U ⊆ V)
    (ha : ∀ i j x, x ∈ U → move (f i) x = move (f j) x) :
    Fintype.card C ≤ (V.card-U.card).factorial := by
  rcases isEmpty_or_nonempty C with hc|⟨c⟩
  · simp [Fintype.card_eq_zero]
  obtain ⟨c⟩ := c
  let R := V \ U
  let S := V \ U.image (move (f c))
  have hs : S.card = V.card-U.card := by
    have hh : U.image (move (f c)) ⊆ V := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact stable _ (hu hx)
    unfold S
    rw [card_sdiff_of_subset hh,
      card_image_of_injective _ (move (f c)).injective]
  have hr : R.card = V.card-U.card := card_sdiff_of_subset hu
  have hm (i : C) (x : R) : move (f i) x ∈ S := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp x.property
    refine mem_sdiff.mpr ⟨stable _ h,fun hh => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    rw [ha c i y hy] at he
    exact h' ((move (f i)).injective he ▸ hy)
  let g (i : C) : R ↪ S :=
    ⟨fun x => ⟨move (f i) x,hm i x⟩,fun x y h =>
      Subtype.ext ((move (f i)).injective (congrArg Subtype.val h))⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    ext x
    have hh : move (f i) x = move (f j) x := by
      by_cases h : x.val ∈ U
      · exact ha i j x h
      exact congrArg (fun p : R ↪ S => (p ⟨x,mem_sdiff.mpr ⟨x.property,h⟩⟩).val) hij
    rw [on_set _ x.property,on_set _ x.property] at hh
    exact hh
  have hh := Fintype.card_le_of_injective g hg
  rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe,hs,hr,
    Nat.descFactorial_self] at hh
  exact hh

end Slots
namespace Slots
variable {X : Type} [DecidableEq X] {V : Finset X}

def fits (S D : I → Finset X) (σ : Equiv.Perm V) := ∀ i, ∀ x ∈ S i, move σ x ∈ D i

theorem assignment (S D : I → Finset X) (hs : ∀ i, S i ⊆ V) :
    (univ.filter (fits (V := V) S D)).card ≤
      (∏ i, (D i).card.descFactorial (S i).card) *
      (V.card - (univ.biUnion S).card).factorial := by
  let C := univ.filter (fits (V := V) S D)
  let code (σ : C) (i : I) : S i ↪ D i :=
    ⟨fun x => ⟨move σ.val x,(mem_filter.mp σ.property).2 i x x.property⟩,
      fun x y h => Subtype.ext ((move σ.val).injective (congrArg Subtype.val h))⟩
  let R := (i : I) → S i ↪ D i
  have ht : univ.biUnion S ⊆ V := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hs i hi
  have hh (r : R) : (univ.filter (fun σ : C => code σ = r)).card ≤
      (V.card - (univ.biUnion S).card).factorial := by
    let B := univ.filter (fun σ : C => code σ = r)
    let f (z : B) : Equiv.Perm V := z.val.val
    rw [← Fintype.card_coe]
    refine fixed f (fun a b h => Subtype.ext (Subtype.ext h)) ht ?_
    intro a b x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have he : code a.val = code b.val :=
      (mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm
    exact congrArg (fun p : R => (p i ⟨x,hi⟩).val) he
  have he := sum_le_sum (s := (univ : Finset R)) fun r _ => hh r
  have hc : ∑ r : R, (univ.filter (fun σ : C => code σ = r)).card = C.card := by
    have hg := sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := code)
      (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
    simpa using hg
  rw [hc,sum_const,smul_eq_mul,card_univ] at he
  unfold R at he
  simp only [Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_coe] at he
  exact he

end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
variable {X : Type} [DecidableEq X] [DecidableEq I] {V : Finset X}

def allow (σ : Equiv.Perm V) (D S : Finset X) := ∀ x ∈ S, move σ x ∈ D

def localSum (E : Finset (Finset X)) (D : Finset X) (w : Finset X → ℝ)
    (σ : Equiv.Perm V) := ∑ S ∈ E, if allow σ D S then w S else 0

def factor (E : Finset (Finset X)) (i : ℕ) (w r : Finset X → ℝ) :=
  ∑ S ∈ E, w S * (i.descFactorial S.card:ℝ) * r S

theorem expand (E : Finset (Finset X)) (D : I → Finset X) (w : I → Finset X → ℝ) :
    ∑ σ : Equiv.Perm V, ∏ i, localSum E (D i) (w i) σ =
      ∑ S ∈ Fintype.piFinset (fun _ : I => E),
        ((univ.filter (fits (V := V) S D)).card:ℝ) * ∏ i, w i (S i) := by
  unfold localSum
  simp only [prod_univ_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro σ _
  split
  · rename_i h
    exact prod_congr rfl fun i _ => ite_eq_left (show allow σ (D i) (S i) from h i)
  rename_i h
  have he : ∃ i, ¬allow σ (D i) (S i) := by
    by_contra! hh
    exact h hh
  obtain ⟨i,hi⟩ := he
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [DecidableEq X] in
theorem shift (E : Finset (Finset X)) (D : I → Finset X) (w : I → Finset X → ℝ)
    (c : A → ℝ) (r : A → Finset X → ℝ) (x : ℝ) :
    x * ∑ a, c a * ∏ i, factor E (D i).card (w i) (r a) =
      ∑ S ∈ Fintype.piFinset (fun _ : I => E),
        (∏ i, ((D i).card.descFactorial (S i).card:ℝ)) *
          (x * ∑ a, c a * ∏ i, r a (S i)) * ∏ i, w i (S i) := by
  unfold factor
  simp only [prod_univ_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
variable {X : Type} [DecidableEq X] [DecidableEq I] {V : Finset X}

theorem average (E : Finset (Finset X)) (D : I → Finset X) (w : I → Finset X → ℝ)
    (c : A → ℝ) (r : A → Finset X → ℝ)
    (he : ∀ S ∈ E, S ⊆ V) (hw : ∀ i S, 0 ≤ w i S)
    (hc : ∀ a, 0 ≤ c a) (hr : ∀ a S, 0 ≤ r a S)
    (hd : ∀ S : I → Finset X, (∀ i, S i ∈ E) → ∀ σ : Equiv.Perm V, fits S D σ →
      ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
        V.card.factorial * ∑ a, c a * ∏ i, r a (S i)) :
    ∑ σ : Equiv.Perm V, ∏ i, localSum E (D i) (w i) σ ≤
      V.card.factorial * ∑ a, c a * ∏ i, factor E (D i).card (w i) (r a) := by
  rw [expand,shift]
  apply sum_le_sum
  intro S hs
  have hs' := Fintype.mem_piFinset.mp hs
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hw i _)
  have hh := Nat.cast_le (α := ℝ) |>.mpr (assignment (V := V) S D (fun i => he _ (hs' i)))
  rw [Nat.cast_mul,Nat.cast_prod] at hh
  by_cases h : (univ.filter (fits (V := V) S D)).Nonempty
  · obtain ⟨σ,hσ⟩ := h
    exact hh.trans (mul_le_mul_of_nonneg_left (hd S hs' σ (mem_filter.mp hσ).2)
      (prod_nonneg fun _ _ => by positivity))
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun a _ => mul_nonneg (hc a)
      (prod_nonneg fun _ _ => hr _ _)))

end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

def rename (σ : Equiv.Perm V) (P : Finset (Block n)) :=
  P.image (fun D => D.image (move σ))

theorem reverse_block (σ : Equiv.Perm V) (D : Block n) :
    (D.image (move σ)).image (move σ.symm) = D := by
  rw [image_image,show move σ.symm ∘ move σ = id by funext x; exact move_back σ x,image_id]

theorem reverse (σ : Equiv.Perm V) (P : Finset (Block n)) :
    rename σ.symm (rename σ P) = P := by
  unfold rename
  rw [image_image]
  simp [Function.comp_def,reverse_block]

theorem block_inj (σ : Equiv.Perm V) : Function.Injective (fun D : Block n => D.image (move σ)) :=
  Function.LeftInverse.injective (g := fun D : Block n => D.image (move σ.symm)) (reverse_block σ)

theorem legal (σ : Equiv.Perm V) (hp : P ∈ parts V b k) : rename σ P ∈ parts V b k := by
  obtain ⟨he,hc,hu,hd⟩ := mem_filter.mp hp
  have hh {D} (h : D ∈ P) : D ∈ blocks V b := mem_powerset.mp he h
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_,?_⟩
  · intro U hU
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hU
    obtain ⟨hs,hb⟩ := mem_filter.mp (hh hD)
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact stable _ (mem_powerset.mp hs hx)
    rwa [card_image_of_injective _ (move σ).injective]
  · exact (card_image_of_injective _ (block_inj σ)).trans hc
  · ext v
    rw [mem_biUnion]
    constructor
    · rintro ⟨U,hU,hv⟩
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hU
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact stable _ (mem_powerset.mp (mem_filter.mp (hh hD)).1 hx)
    intro hv
    have ht := stable σ.symm hv
    have hx : move σ.symm v ∈ P.biUnion id := by rw [hu];exact ht
    obtain ⟨D,hD,hv'⟩ := mem_biUnion.mp hx
    exact ⟨D.image (move σ),mem_image_of_mem _ hD,mem_image.mpr
      ⟨move σ.symm v,hv',move_back σ.symm v⟩⟩
  intro U hU W hW hn
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hU
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hW
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,he⟩ := mem_image.mp hv'
  exact disjoint_left.mp (hd D hD A hA (by rintro rfl;exact hn rfl)) hx
    ((move σ).injective he ▸ hy)

end Slots
namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

theorem symmetrize (b k : ℕ) (V : Block n) (f : Finset (Block n) → ℝ) :
    (V.card.factorial:ℝ) * ∑ P ∈ parts V b k, f P =
    ∑ P ∈ parts V b k, ∑ σ : Equiv.Perm V, f (rename σ.symm P) := by
  rw [sum_comm]
  have h (σ : Equiv.Perm V) : ∑ P ∈ parts V b k, f (rename σ.symm P) =
      ∑ P ∈ parts V b k, f P := by
    exact sum_bij' (fun P _ => rename σ.symm P) (fun P _ => rename σ P)
      (fun _ hp => legal σ.symm hp) (fun _ hp => legal σ hp)
      (fun _ _ => reverse σ.symm _) (fun _ _ => reverse σ _) (fun _ _ => rfl)
  rw [sum_congr rfl (fun σ _ => h σ),sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,
    Fintype.card_coe]

theorem reduce (Y : Finset (Label n b)) (V : Block n) (k : ℕ) (r : ℝ)
    (h : ∀ P ∈ parts V b k, ∑ σ : Equiv.Perm V, (survival Y (rename σ.symm P):ℝ) ≤
      V.card.factorial * ((fibre Y).card * exp r * ∏ D ∈ P, fair D)) :
    Residue.control Y V k r := by
  unfold Residue.control
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<V.card.factorial by exact_mod_cast Nat.factorial_pos _)
  rw [symmetrize,mass,mul_sum,mul_sum]
  exact sum_le_sum h

theorem fair_same (σ : Equiv.Perm V) (P : Finset (Block n)) :
    ∏ U ∈ rename σ P, fair U = ∏ D ∈ P, fair D := by
  rw [rename,prod_image (block_inj σ).injOn]
  simp only [fair,card_image_of_injective _ (move σ).injective]

end Slots
namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

def bound (P : Finset (Block n)) (E : Finset (Block n)) (w d : Block n → ℝ)
    (σ : Equiv.Perm V) :=
  ∏ i : P, localSum E i.val (fun S => d i.val * w S) σ

theorem sufficient (Y : Finset (Label n b)) (V : Block n) (k : ℕ) (r : ℝ)
    (E : Finset (Block n)) (w d : Block n → ℝ) (c : A → ℝ) (q : A → Block n → ℝ)
    (he : ∀ S ∈ E, S ⊆ V) (hw : ∀ S, 0 ≤ w S) (hd : ∀ D, 0 ≤ d D)
    (hc : ∀ a, 0 ≤ c a) (hq : ∀ a S, 0 ≤ q a S)
    (hden : ∀ P ∈ parts V b k, ∀ S : P → Block n, (∀ i, S i ∈ E) →
      ∀ σ : Equiv.Perm V, fits S Subtype.val σ →
      ((V.card - (univ.biUnion S).card).factorial : ℝ) ≤
        V.card.factorial * ∑ a, c a * ∏ i, q a (S i))
    (hcost : ∀ P ∈ parts V b k,
      ∑ a, c a * ∏ i : P, factor E i.val.card (fun S => d i.val * w S) (q a) ≤ exp r)
    (hlaw : ∀ P ∈ parts V b k, ∀ σ : Equiv.Perm V,
      (survival Y (rename σ.symm P):ℝ) ≤
        (fibre Y).card * (bound P E w d σ * ∏ D ∈ P, fair D)) :
    Residue.control Y V k r := by
  apply reduce
  intro P hp
  have ha := average E (fun i : P => i.val) (fun i S => d i.val * w S) c q
    he (fun i S => mul_nonneg (hd _) (hw _)) hc hq (hden P hp)
  have he' : ∑ σ : Equiv.Perm V, bound P E w d σ ≤ V.card.factorial * exp r :=
    ha.trans (mul_le_mul_of_nonneg_left (hcost P hp) (by positivity))
  apply (sum_le_sum (s := univ) (fun σ _ => hlaw P hp σ)).trans
  rw [← mul_sum,← sum_mul]
  have hf : 0 ≤ ∏ D ∈ P, fair D := prod_nonneg fun D _ => by unfold fair; positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' hf)
    (Nat.cast_nonneg (α := ℝ) (fibre Y).card)).trans_eq (by ring)
end Slots

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)} {H : ER.Edges n}

def marked (H : ER.Edges n) (D : Block n) := inside D ∩ H
def points (E : ER.Edges n) : Block n := E.image Prod.fst ∪ E.image Prod.snd
def supports (H : ER.Edges n) (V : Block n) :=
  V.powerset.filter fun S => points (marked H S) = S

theorem point_subset (H : ER.Edges n) (D : Block n) :
    points (marked H D) ⊆ D := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact (mem_product.mp (mem_filter.mp (mem_inter.mp he).1).1).1
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact (mem_product.mp (mem_filter.mp (mem_inter.mp he).1).1).2

theorem closed (H : ER.Edges n) (D : Block n) :
    marked H (points (marked H D)) = marked H D := by
  apply Subset.antisymm
  · exact inter_subset_inter (Residue.smaller (point_subset H D)) (Subset.refl _)
  intro e he
  obtain ⟨h,h'⟩ := mem_inter.mp he
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _
    (mem_image_of_mem Prod.fst he),mem_union_right _ (mem_image_of_mem Prod.snd he)⟩,
    (mem_filter.mp h).2⟩,h'⟩

def activity (H : ER.Edges n) (u : ℝ) (S : Block n) :=
  if S = ∅ then 1 else u^(marked H S).card - 1

theorem activity_nn {u : ℝ} (hu : 1 ≤ u) (S : Block n) : 0 ≤ activity H u S := by
  unfold activity
  split
  · exact zero_le_one
  exact sub_nonneg.mpr (one_le_pow₀ hu)

theorem allows (σ : Equiv.Perm V) (D S : Block n) :
    allow σ D S ↔ S ⊆ D.image (move σ.symm) := by
  constructor
  · intro h x hx
    exact mem_image.mpr ⟨move σ x,h x hx,move_back σ x⟩
  intro h x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (h hx)
  rwa [show move σ (move σ.symm y) = y from move_back σ.symm y]

end Slots
namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)} {H : ER.Edges n}

theorem expand_one (σ : Equiv.Perm V) (D : Block n) (hd : D ⊆ V) {u : ℝ} (hu : 1 ≤ u) :
    u^(marked H (D.image (move σ.symm))).card ≤
      localSum (supports H V) D (activity H u) σ := by
  let A := D.image (move σ.symm)
  let S := points (marked H A)
  have he : marked H S = marked H A := closed H A
  have ha : A ⊆ V := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact stable _ (hd hy)
  have hs : S ∈ supports H V :=
    mem_filter.mpr ⟨mem_powerset.mpr ((point_subset H A).trans ha),by rw [he]⟩
  have h0 : (∅ : Block n) ∈ supports H V := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [points,marked,inside]⟩
  have hx : allow σ D S := (allows σ D S).mpr (point_subset H A)
  have hg : allow σ D ∅ := by simp [allow]
  have hm : ({S,∅} : Finset (Block n)) ⊆ supports H V :=
    insert_subset hs (singleton_subset_iff.mpr h0)
  unfold localSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm (fun U _ _ =>
    by split; exact activity_nn hu U; exact le_rfl))
  change u^(marked H A).card ≤ _
  by_cases hn : S = ∅
  · rw [← he,hn]
    simp [activity,hg,marked,inside]
  rw [sum_insert (by simpa using hn),sum_singleton,ite_eq_left hx,ite_eq_left hg,
    activity,activity,ite_eq_right hn,he]
  simp

end Slots
namespace Slots
open Residue
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)} {H : ER.Edges n}

theorem multi (H : ER.Edges n) (σ : Equiv.Perm V) (hp : P ∈ parts V b k)
    {u : ℝ} (hu : 1 ≤ u) :
    u^(internal (rename σ.symm P) ∩ H).card ≤
      bound P (supports H V) (activity H u) (fun _ => 1) σ := by
  let f (D : Block n) := marked H (D.image (move σ.symm))
  have hs : internal (rename σ.symm P) ∩ H ⊆ P.biUnion f := by
    intro e h
    obtain ⟨he,hH⟩ := mem_inter.mp h
    obtain ⟨U,hU,hu⟩ := mem_biUnion.mp he
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hU
    exact mem_biUnion.mpr ⟨D,hd,mem_inter.mpr ⟨hu,hH⟩⟩
  have hc : (P.biUnion f).card ≤ ∑ D : P, (f D).card := by
    change _ ≤ ∑ D ∈ P.attach, (f D.val).card
    rw [Finset.sum_attach P (fun D => (f D).card)]
    exact card_biUnion_le
  refine (pow_le_pow_right₀ hu ((card_le_card hs).trans hc)).trans ?_
  rw [← prod_pow_eq_pow_sum]
  have hu' := zero_le_one.trans hu
  unfold bound
  simp only [one_mul]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro D _
  exact expand_one σ D.val
    (mem_powerset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp hp).1 D.property)).1) hu

theorem single (Y : Finset (Label n b)) (σ : Equiv.Perm V) (hp : P ∈ parts V b k) :
    (survival Y (rename σ.symm P):ℝ) ≤
      (fibre Y).card * (bound P (supports (Zigzag.holes Y) V)
        (activity (Zigzag.holes Y) 2) (fun _ => 1) σ * ∏ D ∈ P, fair D) := by
  refine (Residue.single Y (legal σ.symm hp)).trans ?_
  rw [fair_same]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (multi _ σ hp (by norm_num : (1:ℝ) ≤ 2))
    (prod_nonneg fun D _ => by unfold fair;positivity)) (by positivity)

end Slots
#print axioms Slots.assignment
#print axioms Slots.sufficient
#print axioms Slots.single

end Response.Zigzag.Replica
end
