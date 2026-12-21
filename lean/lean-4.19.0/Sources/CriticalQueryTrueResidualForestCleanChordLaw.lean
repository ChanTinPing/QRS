module

public import CriticalQueryTrueResidualForestCleanChord
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestHomCollisionMass (H : Finset X) (G : SimpleGraph X) (t : ForestShape) : ℝ := by
  classical
  exact (((forestLabelings H G t none).filter
    (fun x=>¬Function.Injective (forestPosLabel t x))).card:ℝ) /
      ((forestLabelings H G t none).card:ℝ)

def forestCleanChordMoment (H : Finset X) (G : SimpleGraph X) (t : ForestShape) (j : ℕ) : ℝ :=
  forestExpect (forestLabelings H G t none)
    (fun _=>1/((forestLabelings H G t none).card:ℝ))
    (fun x=>(Nat.choose (forestCleanChordNumber G t x) j:ℝ))

/-- No-clean-chord and true induced-copy mass differ only on label
collisions, both evaluated under the actual uniform hom count. -/
theorem forest_clean_chord_collision_gap (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (hL : 0<(forestLabelings H G t none).card) :
    |forestInducedCount H G t none ∅/((forestLabelings H G t none).card:ℝ) -
        forestExpect (forestLabelings H G t none)
          (fun _=>1/((forestLabelings H G t none).card:ℝ))
          (fun x=>if forestCleanChordNumber G t x=0 then 1 else 0)|≤forestHomCollisionMass H G t := by
  classical
  let L := forestLabelings H G t none
  let A := L.filter (fun x=>¬forestBad G t none ∅ x)
  let B := L.filter (fun x=>forestCleanChordNumber G t x=0)
  let C := L.filter (fun x=>¬Function.Injective (forestPosLabel t x))
  have hAB : A⊆B := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨h1,((forest_induced_empty_iff_clean H G t a h1).mp h2).2⟩
  have hBA : B⊆A∪C := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    by_cases hI : Function.Injective (forestPosLabel t a)
    · exact mem_union_left _ (mem_filter.mpr ⟨h1,(forest_induced_empty_iff_clean H G t a h1).mpr ⟨hI,h2⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1,hI⟩)
  have h1 : (A.card:ℝ)≤(B.card:ℝ) := by exact_mod_cast card_le_card hAB
  have h2 : (B.card:ℝ)≤(A.card:ℝ)+(C.card:ℝ) := by
    exact_mod_cast (card_le_card hBA).trans (card_union_le A C)
  have he : forestExpect L (fun _=>1/(L.card:ℝ)) (fun x=>if forestCleanChordNumber G t x=0 then 1 else 0)=
      (B.card:ℝ)/(L.card:ℝ) := by
    unfold forestExpect
    simp only [mul_ite,mul_one,mul_zero,←sum_filter,sum_const,nsmul_eq_mul,B]
    ring
  change |(A.card:ℝ)/(L.card:ℝ)-forestExpect L (fun _=>1/(L.card:ℝ))
    (fun x=>if forestCleanChordNumber G t x=0 then 1 else 0)|≤(C.card:ℝ)/(L.card:ℝ)
  have hL' : 0<(L.card:ℝ) := by exact_mod_cast hL
  rw [he,←sub_div,abs_div,abs_of_pos hL']
  apply div_le_div_of_nonneg_right _ hL'.le
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith only [h2]

/-- Final finite bridge from the actual clean-chord moments of ordinary
host embeddings to the actual induced count's common nonedge factor. -/
theorem forest_clean_chord_relative_count (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (m : ℕ) (p : ℝ) (err : ℕ→ℝ)
    (hL : 0<(forestLabelings H G t none).card)
    (hp : 0≤p) (hp1 : p≤1) (hsmall : ((forestChordPairs t).card:ℝ)*p≤1/2)
    (hMom : ∀ j≤m+1, |forestCleanChordMoment H G t j-
      ((forestChordPairs t).card.choose j:ℝ)*p^j|≤err j) :
    |forestInducedCount H G t none ∅/((forestLabelings H G t none).card:ℝ) /
      (1-p)^(forestChordPairs t).card-1|≤
      2*(forestHomCollisionMass H G t+(∑ j ∈ range (m+2),err j)+3*(((forestChordPairs t).card:ℝ)*p)^(m+1)) := by
  exact chord_factorial_moments_to_relative (forestLabelings H G t none)
    (fun _=>1/((forestLabelings H G t none).card:ℝ)) (forestCleanChordNumber G t)
    (forestChordPairs t).card m p err _ _ (fun _ _=>by positivity) hp hp1 hsmall
    (forest_clean_chord_collision_gap H G t hL) hMom

end
end JSP960.CriticalQuery.FixedSample
