module

public import ZigzagTagAvoidLaw
public import ZigzagCubeLogAvoidance
@[expose] public section

/-! The abstract neighbors in the cube are joined by a common free pair.
Every ordered triple from the hazard bound is therefore counted by the
retained two-seed charge. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

theorem taggedCubeSupport_sub (R : ER.Edges n) (A : Finset (Label n b)) :
    taggedCubeSupport R A ⊆ taggedCube (b:=b) R := by
  have legal : A.biUnion (fun s => inside s.val) ⊆ ER.pairs n := fun e he => by
    obtain ⟨s,_,he⟩ := mem_biUnion.mp he
    exact inside_subset s.val he
  exact union_subset_union (image_subset_image (sdiff_subset_sdiff_left R legal))
    (image_subset_image (subset_univ _))

theorem taggedCubeSupport_nonempty (R : ER.Edges n) (s : Label n b) :
    (taggedCubeSupport R {s}).Nonempty :=
  ⟨Sum.inr s, mem_union_right _ (mem_image.mpr ⟨s,mem_singleton_self _,rfl⟩)⟩

theorem taggedCubeOdds_nonneg (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) (e : TagCoordinate n b) :
    0 ≤ taggedCubeOdds θ z e := by
  cases e with
  | inl e => exact (Real.exp_pos _).le
  | inr s => exact div_nonneg (nn s) (sub_nonneg.mpr (strict s).le)

theorem cubePairMass_tagged (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) {s t : Label n b} (neq : s ≠ t) :
    cubePairMass (taggedCube R) (taggedCubeOdds θ z) (fun u => taggedCubeSupport R {u}) s t =
      taggedPair R θ z s t := by
  unfold cubePairMass
  rw [← taggedCube_pair R θ z nn strict neq,← cubeSupport_biUnion]
  apply oddsProbability_congr
  intro S _
  rw [biUnion_insert,singleton_biUnion,union_subset_iff]

theorem cubeTripleMass_tagged (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (strict : ∀ s, z s < 1) {s t u : Label n b}
    (st : s ≠ t) (su : s ≠ u) (tu : t ≠ u) :
    cubeTripleMass (taggedCube R) (taggedCubeOdds θ z) (fun v => taggedCubeSupport R {v}) s t u =
      taggedTriple R θ z s t u := by
  unfold cubeTripleMass
  rw [← taggedCube_triple R θ z nn strict st su tu,← cubeSupport_biUnion]
  apply oddsProbability_congr
  intro S _
  rw [biUnion_insert,biUnion_insert,singleton_biUnion,union_subset_iff,union_subset_iff]

theorem taggedCubeSupport_overlap (R : ER.Edges n) {s t : Label n b} (h : s ≠ t)
    (meet : ¬ Disjoint (taggedCubeSupport R {t}) (taggedCubeSupport R {s})) :
    ¬ Disjoint (inside t.val) (inside s.val) := by
  obtain ⟨e,et,es⟩ := not_disjoint_iff.mp meet
  simp only [taggedCubeSupport,singleton_biUnion,mem_union,mem_image,mem_singleton,
    exists_eq_left,mem_sdiff] at et es
  rcases et with ⟨f,⟨ft,_⟩,rfl⟩|rfl
  · rcases es with ⟨y,⟨fs,_⟩,eq⟩|eq
    · exact not_disjoint_iff.mpr ⟨f,ft,Sum.inl.inj eq ▸ fs⟩
    · cases eq
  · rcases es with ⟨y,_,eq⟩|eq
    · cases eq
    · exact (h (Sum.inr.inj eq)).elim

theorem labelOverlap_of_meet {S U : Finset (Fin n)} (h : ¬ Disjoint (inside S) (inside U)) :
    2 ≤ (S ∩ U).card := by
  obtain ⟨e,hs,hu⟩ := not_disjoint_iff.mp h
  have p := card_pos.mpr ⟨e,mem_inter.mpr ⟨hs,hu⟩⟩
  rw [← inside_inter,inside_size] at p
  exact Nat.le_of_not_gt (fun hm => p.ne' (Nat.choose_eq_zero_of_lt hm))

theorem taggedCube_third (R : ER.Edges n) {s t u : Label n b} (su : s ≠ u) (tu : t ≠ u)
    (ret : retained R u) (meet : ¬ Disjoint (taggedCubeSupport R {u}) (taggedCubeSupport R {s}) ∨
      ¬ Disjoint (taggedCubeSupport R {u}) (taggedCubeSupport R {t})) :
    u ∈ (thirdNeighbors R s t).filter (fun u => u ≠ s ∧ u ≠ t) := by
  have touch : ¬ Disjoint (inside (s.val ∪ t.val)) (inside u.val) := by
    intro dis
    exact meet.elim (fun h => taggedCubeSupport_overlap R su h
      (dis.symm.mono_right (Residue.smaller subset_union_left)))
      (fun h => taggedCubeSupport_overlap R tu h (dis.symm.mono_right (Residue.smaller subset_union_right)))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ret,labelOverlap_of_meet touch⟩,Ne.symm su,Ne.symm tu⟩

end Response.Zigzag.Replica.FibreRepair
