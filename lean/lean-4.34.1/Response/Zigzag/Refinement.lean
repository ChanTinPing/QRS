module

public import Response.Zigzag.Conditional
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n k b : ℕ} {G : Graph n} {P : Finset (Block n)}

structure Colour (G : Graph n) (P : Finset (Block n)) : Prop where
  full : ∀ D ∈ P, D.Nonempty
  cover : ∀ i, ∃ D ∈ P, i ∈ D
  apart : ∀ D ∈ P, ∀ U ∈ P, D ≠ U → Disjoint D U
  legal : ∀ D ∈ P, Disjoint G.val (inside D)

theorem initial (G : Graph n) : ∃ P, Colour G P ∧ P.card ≤ chi G := by
  obtain ⟨f,hf⟩ := (chi_le G (chi G)).mp le_rfl
  let d (i : Fin (chi G)) : Block n := univ.filter (fun v => f v = i)
  let P := (univ.image d).filter (fun D => D.Nonempty)
  have he {v : Fin n} {i} : v ∈ d i ↔ f v = i := by simp [d]
  have hx {D} (h : D ∈ P) : ∃ i, d i = D := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp h).1
    exact ⟨i,hi⟩
  refine ⟨P,⟨fun _ h => (mem_filter.mp h).2,?_,?_,?_⟩,
    (card_filter_le _ _).trans (card_image_le.trans (by simp))⟩
  · intro v
    have hv : v ∈ d (f v) := he.mpr rfl
    exact ⟨d (f v),mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),v,hv⟩,hv⟩
  · intro D hd U hu hne
    obtain ⟨i,rfl⟩ := hx hd
    obtain ⟨j,rfl⟩ := hx hu
    exact disjoint_left.mpr fun _ h h' => hne (congrArg d ((he.mp h).symm.trans (he.mp h')))
  intro D hd
  obtain ⟨i,rfl⟩ := hx hd
  apply disjoint_left.mpr
  intro e h h'
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h').1
  exact hf e h ((he.mp ha).trans (he.mp hb).symm)

theorem Colour.sum (hp : Colour G P) : ∑ D ∈ P, D.card = n := by
  have he : P.biUnion id = univ := eq_univ_of_forall fun i => mem_biUnion.mpr (hp.cover i)
  have hs : (P.biUnion id).card = ∑ D ∈ P, D.card :=
    card_biUnion (fun D hd U hu hne => hp.apart D hd U hu hne)
  simpa [he] using hs.symm

def splitOff (P : Finset (Block n)) (D : Block n) (i : Fin n) :=
  insert ({i} : Block n) (insert (D.erase i) (P.erase D))

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n k b : ℕ} {G : Graph n} {P : Finset (Block n)} {D : Block n} {i : Fin n}

theorem smaller {D U : Block n} (h : D ⊆ U) : inside D ⊆ inside U :=
  fun _ he => mem_filter.mpr ⟨product_subset_product h h (mem_filter.mp he).1,(mem_filter.mp he).2⟩

theorem Colour.split (hp : Colour G P) (hd : D ∈ P) (hi : i ∈ D) (hs : 2 ≤ D.card) :
    Colour G (splitOff P D i) ∧ (splitOff P D i).card = P.card+1 := by
  let A : Block n := {i}
  let B := D.erase i
  have ha : A ⊆ D := singleton_subset_iff.mpr hi
  have hb : B ⊆ D := erase_subset _ _
  have hn : Disjoint A B := disjoint_singleton_left.mpr (notMem_erase i D)
  have he : B.Nonempty := card_pos.mp (by rw [show B = D.erase i from rfl,card_erase_of_mem hi]; omega)
  have hdis {U} (hu : U ∈ P.erase D) : Disjoint D U :=
    hp.apart D hd U (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm
  have hm {U} (hu : U ∈ splitOff P D i) : U = A ∨ U = B ∨ U ∈ P.erase D := by
    simpa only [splitOff,mem_insert] using hu
  have hA : A.Nonempty := singleton_nonempty _
  have hne : A ≠ B := fun h => he.ne_empty (disjoint_self.mp (h ▸ hn : Disjoint B B))
  have hB : B ∉ P.erase D := fun h => he.ne_empty (disjoint_self.mp ((hdis h).mono_left hb))
  have hA' : A ∉ insert B (P.erase D) := fun h =>
    (mem_insert.mp h).elim hne (fun h => hA.ne_empty (disjoint_self.mp ((hdis h).mono_left ha)))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro U hu
    rcases hm hu with rfl|rfl|hu
    · exact hA
    · exact he
    exact hp.full _ (mem_erase.mp hu).2
  · intro v
    obtain ⟨U,hu,hv⟩ := hp.cover v
    by_cases h : U = D
    · subst U
      by_cases h' : v = i
      · exact ⟨A,mem_insert_self _ _,by simp [A,h']⟩
      exact ⟨B,mem_insert_of_mem (mem_insert_self _ _),mem_erase.mpr ⟨h',hv⟩⟩
    exact ⟨U,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h,hu⟩)),hv⟩
  · intro U hu V hv ne
    rcases hm hu with rfl|rfl|hu <;> rcases hm hv with rfl|rfl|hv
    · exact (ne rfl).elim
    · exact hn
    · exact (hdis hv).mono_left ha
    · exact hn.symm
    · exact (ne rfl).elim
    · exact (hdis hv).mono_left hb
    · exact ((hdis hu).mono_left ha).symm
    · exact ((hdis hu).mono_left hb).symm
    exact hp.apart _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2 ne
  · intro U hu
    rcases hm hu with rfl|rfl|hu
    · exact (hp.legal D hd).mono_right (smaller ha)
    · exact (hp.legal D hd).mono_right (smaller hb)
    exact hp.legal _ (mem_erase.mp hu).2
  change (insert A (insert B (P.erase D))).card = _
  rw [card_insert_of_notMem hA',card_insert_of_notMem hB,card_erase_of_mem hd]
  have := card_pos.mpr (show P.Nonempty from ⟨D,hd⟩)
  omega

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n k b : ℕ} {G : Graph n} {P : Finset (Block n)} {D : Block n} {i : Fin n}

def giants (b : ℕ) (P : Finset (Block n)) :=
  univ.filter (fun t : Label n (b+1) => ∃ D ∈ P, t.val ⊆ D)

theorem Colour.giants_le (hp : Colour G P) (b : ℕ) :
    (giants b P).card ≤ count (b+1) G := by
  refine card_le_card ?_
  intro t ht
  obtain ⟨_,D,hd,hs⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_univ _,(hp.legal D hd).mono_right (smaller hs)⟩

theorem Colour.loss (hp : Colour G P) (hd : D ∈ P) (hi : i ∈ D)
    (hb : 1 ≤ b) (hs : b < D.card) :
    (giants b (splitOff P D i)).card < (giants b P).card := by
  have ha (t : Label n (b+1)) (h : t ∈ giants b (splitOff P D i)) :
      t.val ⊆ D.erase i ∨ ∃ U ∈ P.erase D, t.val ⊆ U := by
    obtain ⟨_,U,hu,hh⟩ := mem_filter.mp h
    simp only [splitOff,mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · have h' := card_le_card hh
      rw [(mem_powersetCard.mp t.property).2,card_singleton] at h'
      omega
    · exact Or.inl hh
    exact Or.inr ⟨U,hu,hh⟩
  apply card_lt_card
  constructor
  · intro t h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases ha t h with hh|⟨U,hu,hh⟩
    · exact ⟨D,hd,hh.trans (erase_subset _ _)⟩
    exact ⟨U,(mem_erase.mp hu).2,hh⟩
  intro h
  obtain ⟨U,hu,hU,hc⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr hi) (by simp) (show b+1 ≤ D.card from hs)
  let t : Label n (b+1) := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩⟩
  have ht : i ∈ t.val := hu (mem_singleton_self _)
  rcases ha t (h (mem_filter.mpr ⟨mem_univ _,D,hd,hU⟩)) with hh|⟨V,hv,hh⟩
  · exact notMem_erase i D (hh ht)
  exact disjoint_left.mp (hp.apart V (mem_erase.mp hv).2 D hd (mem_erase.mp hv).1) (hh ht) hi


theorem capped (G : Graph n) (hb : 1 ≤ b) (hs : chi G + count (b+1) G ≤ k) :
    ∃ P, Colour G P ∧ P.card ≤ k ∧ ∀ D ∈ P, D.card ≤ b := by
  obtain ⟨P,hp,hk⟩ := initial G
  have he := (Nat.add_le_add hk (hp.giants_le b)).trans hs
  clear hk hs
  generalize hn : (giants b P).card = a at he
  induction a using Nat.strong_induction_on generalizing P with
  | ind a ih =>
    by_cases h : ∀ D ∈ P, D.card ≤ b
    · exact ⟨P,hp,by omega,h⟩
    push Not at h
    obtain ⟨D,hd,hs⟩ := h
    obtain ⟨i,hi⟩ := hp.full D hd
    have hh := hp.loss hd hi hb hs
    obtain ⟨hp',hc⟩ := hp.split hd hi (by omega)
    rw [hn] at hh
    exact ih _ hh _ hp' rfl (by omega)

end Residue
namespace Residue
variable {n k b : ℕ} {G : Graph n} {P : Finset (Block n)}

theorem exact_size (G : Graph n) (hb : 1 ≤ b) (hs : chi G + count (b+1) G ≤ k)
    (hk : k ≤ n) : ∃ P, Colour G P ∧ P.card = k ∧ ∀ D ∈ P, D.card ≤ b := by
  obtain ⟨P,hp,he,hc⟩ := capped G hb hs
  clear hs
  generalize hn : k-P.card = a
  induction a generalizing P with
  | zero => exact ⟨P,hp,by omega,hc⟩
  | succ a ih =>
    have hh : ∃ D ∈ P, 2 ≤ D.card := by
      by_contra! h
      have hh := sum_le_sum (s := P) (f := card) (g := fun _ => 1)
        (fun D hd => Nat.le_of_lt_succ (h D hd))
      rw [hp.sum,sum_const,smul_eq_mul,mul_one] at hh
      omega
    obtain ⟨D,hd,hs⟩ := hh
    obtain ⟨i,hi⟩ := hp.full D hd
    obtain ⟨hp',hc'⟩ := hp.split hd hi hs
    refine ih _ hp' (by omega) ?_ (by omega)
    intro U hu
    simp only [splitOff,mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · simpa using hb
    · exact (card_le_card (erase_subset _ _)).trans (hc D hd)
    exact hc U (mem_erase.mp hu).2

def chosen (b : ℕ) (P : Finset (Block n)) :=
  univ.filter (fun t : Label n b => t.val ∈ P)

theorem chosen_mem {D : Block n} (hd : D ∈ P) (hb : D.card = b) :
    ∃ t ∈ chosen b P, t.val = D :=
  ⟨⟨D,mem_powersetCard.mpr ⟨subset_univ _,hb⟩⟩,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩

theorem Colour.chosen_ok (hp : Colour G P) (b : ℕ) :
    chosen b P ⊆ seen G b ∧ Zigzag.apart (chosen b P) := by
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,hp.legal _ (mem_filter.mp hi).2⟩,?_⟩
  intro i hi j hj hne
  exact hp.apart _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
    (fun h => hne (Subtype.ext h))

theorem chosen_count (b : ℕ) (P : Finset (Block n)) :
    (chosen b P).card = (P.filter fun D => D.card = b).card := by
  have he : (chosen b P).image Subtype.val = P.filter (fun D => D.card = b) := by
    ext D
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨(mem_filter.mp ht).2,(mem_powersetCard.mp t.property).2⟩
    exact fun h => chosen_mem h.1 h.2
  rw [← he,card_image_of_injective _ Subtype.val_injective]

end Residue
namespace Residue
variable {n k b : ℕ} {G : Graph n} {P : Finset (Block n)} {D : Block n}

theorem Colour.outside (hp : Colour G P) (hd : D ∈ P) (hb : D.card ≠ b) :
    Disjoint D (used (chosen b P)) := by
  apply disjoint_left.mpr
  intro i hi hx
  obtain ⟨t,ht,hi'⟩ := mem_biUnion.mp hx
  have hn : D ≠ t.val := by
    rintro rfl
    exact hb (mem_powersetCard.mp t.property).2
  exact disjoint_left.mp (hp.apart D hd _ (mem_filter.mp ht).2 hn) hi hi'

theorem Colour.both (hp : Colour G P) (b : ℕ) :
    Disjoint (used (chosen b P)) (used (chosen (b+1) P)) := by
  apply disjoint_left.mpr
  intro i hi hx
  obtain ⟨t,ht,hi'⟩ := mem_biUnion.mp hi
  exact disjoint_left.mp (hp.outside (mem_filter.mp ht).2
    (by rw [(mem_powersetCard.mp t.property).2]; omega : t.val.card ≠ b+1)) hi' hx

def smalls (b : ℕ) (P : Finset (Block n)) := P.filter (fun D => D.card < b)

theorem split_count (hc : ∀ D ∈ P, D.card ≤ b+1) :
    (smalls b P).card = P.card - (chosen (b+1) P).card - (chosen b P).card := by
  have hc' : P.filter (fun D => ¬D.card = b+1) = P.filter (fun D => D.card ≤ b) := by
    ext D
    simp only [mem_filter]
    grind
  have he : ((P.filter (fun D => D.card ≤ b)).filter (fun D => D.card = b)) =
      P.filter (fun D => D.card = b) := by ext; simp; grind
  have hf : ((P.filter (fun D => D.card ≤ b)).filter (fun D => ¬D.card = b)) =
      smalls b P := by ext; simp [smalls]; grind
  have h := card_filter_add_card_filter_not (s := P) (fun D => D.card = b+1)
  have h' := card_filter_add_card_filter_not (s := P.filter (fun D => D.card ≤ b)) (fun D => D.card = b)
  rw [hc'] at h
  rw [he,hf] at h'
  rw [chosen_count,chosen_count]
  omega

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n k b m : ℕ} {G : Graph n} {P : Finset (Block n)} {D : Block n}

theorem Colour.spare (hp : Colour G P) (hd : D ∈ smalls b P) :
    D ⊆ left (chosen b P) (chosen (b+1) P) := by
  intro i hi
  obtain ⟨hd',hb⟩ := mem_filter.mp hd
  refine mem_compl.mpr (fun h => ?_)
  rcases mem_union.mp h with h|h
  · exact disjoint_left.mp (hp.outside hd' hb.ne) hi h
  exact disjoint_left.mp (hp.outside hd' (by omega : D.card ≠ b+1)) hi h

theorem Colour.rest (hp : Colour G P) (hc : ∀ D ∈ P, D.card ≤ b+1) :
    admits (left (chosen b P) (chosen (b+1) P)) b
      (P.card - (chosen (b+1) P).card - (chosen b P).card) G := by
  refine ⟨smalls b P,mem_filter.mpr ⟨mem_powerset.mpr ?_,split_count hc,?_,?_⟩,?_⟩
  · intro D hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (hp.spare hd),mem_Ico.mpr
      ⟨card_pos.mpr (hp.full D (mem_filter.mp hd).1),(mem_filter.mp hd).2⟩⟩
  · ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨D,hd,hi⟩
      exact hp.spare hd hi
    intro hi
    obtain ⟨D,hd,hD⟩ := hp.cover i
    refine ⟨D,mem_filter.mpr ⟨hd,?_⟩,hD⟩
    by_contra! h
    apply mem_compl.mp hi
    have := hc D hd
    rcases (by omega : D.card = b ∨ D.card = b+1) with hb|hb
    · obtain ⟨t,ht,he⟩ := chosen_mem hd hb
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,he.symm ▸ hD⟩)
    obtain ⟨t,ht,he⟩ := chosen_mem hd hb
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,he.symm ▸ hD⟩)
  · exact fun D hd U hu => hp.apart _ (mem_filter.mp hd).1 _ (mem_filter.mp hu).1
  apply disjoint_left.mpr
  intro e he hx
  obtain ⟨D,hd,hD⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (hp.legal D (mem_filter.mp hd).1) he hD

theorem Colour.realize (hp : Colour G P) (hc : ∀ D ∈ P, D.card ≤ b+1)
    (hs : Tilt.fits n b (chosen b P).card) (ht : (chosen (b+1) P).card ≤ m) :
    feasible b m P.card G :=
  ⟨chosen b P,mem_powerset.mpr (hp.chosen_ok _).1,chosen (b+1) P,
    mem_powerset.mpr (hp.chosen_ok _).1,
    ⟨(hp.chosen_ok _).2,hs,(hp.chosen_ok _).2,ht,hp.both b⟩,hp.rest hc⟩

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n k b z m : ℕ} {G : Graph n}

def heavy (b k : ℕ) (G : Graph n) :=
  ∃ P, Colour G P ∧ P.card = k ∧ ¬Tilt.fits n b (chosen b P).card

theorem extract (hb : 1 ≤ b) (hz : z = b ∨ (z = b+1 ∧ count (b+1) G ≤ m))
    (hk : k ≤ n) (hs : chi G + count (z+1) G ≤ k) (hh : ¬heavy b k G) :
    feasible b m k G := by
  obtain ⟨P,hp,rfl,hc⟩ := exact_size G (by omega : 1 ≤ z) hs hk
  apply hp.realize
  · intro D hd
    exact (hc D hd).trans (by omega)
  · by_contra hn
    exact hh ⟨P,hp,rfl,hn⟩
  rcases hz with rfl|⟨_,hm⟩
  · have he : chosen (z+1) P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hh := hc i.val (mem_filter.mp hi).2
      rw [(mem_powersetCard.mp i.property).2] at hh
      omega
    simp [he]
  have hx : (chosen (b+1) P).card ≤ (seen G (b+1)).card :=
    card_le_card (hp.chosen_ok _).1
  exact hx.trans hm

def lowChi (b m z : ℕ) (r t : ℝ) (G : Graph n) :=
  Root.valid b m G ∧ regular b m (lower b m t G) r G ∧
  ¬heavy b (lower b m t G) G ∧ (z = b ∨ (z = b+1 ∧ count (b+1) G ≤ m)) ∧
  count (z+1) G ≤ t ∧ (chi G:ℝ) ≤ Root.root b m G - 2*t

theorem chromatic (hn : 0 < n) (hb : 50 ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (h : 4*(t+1)*(b:ℝ)^2 ≤ n)
    (hm : 20*m*(b+1) ≤ n) (hs : Mixed.steep n b) (r : ℝ) (z : ℕ) :
    ((univ.filter (lowChi (n := n) b m z r t)).card:ℝ) ≤
      Fintype.card (Graph n) * (n * exp (r-t)) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (at_lower hn hb ht h hm hs r)
  intro G hG
  obtain ⟨hu,hg,hc,he,hz,hq,hl⟩ := mem_filter.mp hG
  have hk := (left_of_root hn hb ht h hg hm hs).1
  have hk' : lower b m t G ≤ n := by
    have h' : (50:ℝ) ≤ b := by exact_mod_cast hb
    exact_mod_cast (show (lower b m t G:ℝ) ≤ n by
      nlinarith [hk.2,Nat.cast_nonneg (α := ℝ) (lower b m t G)])
  refine mem_filter.mpr ⟨hu,hg,hc,extract (by omega) hz hk' ?_ he⟩
  apply Nat.le_floor
  push_cast
  linarith

end Residue
#print axioms Residue.chromatic

end Response.Zigzag.Replica
end
