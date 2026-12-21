module

public import TrueFourCycleDirectClipChord
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section

def liveRimCount (live : Fin 4→Bool) : ℕ :=
  (Finset.univ.filter fun j=>live j=true).card

/-- For each changed live cell, every other live cell pays the small
clipped-survival factor; all absent cells pay the actual centering. -/
theorem clipped_four_rim_coefficients (c : Fin 4→ℝ) (live : Fin 4→Bool) (p b : ℝ) :
    let w : Fin 4→ℝ := fun j=>if live j then b else p
    let z : Fin 4→ℝ := fun j=>if live j then c j else 0
    z 0*w 1*w 2*w 3+w 0*z 1*w 2*w 3+w 0*w 1*z 2*w 3+w 0*w 1*w 2*z 3 =
      p^(4-liveRimCount live)*b^(liveRimCount live-1)*(∑ j,z j) := by
  intro w z
  rw [Fin.sum_univ_four]
  unfold liveRimCount
  rw [show (Finset.univ : Finset (Fin 4))={0,1,2,3} by decide]
  cases h0 : live 0 <;> cases h1 : live 1 <;> cases h2 : live 2 <;> cases h3 : live 3 <;>
    simp (disch := decide) [w, z, h0, h1, h2, h3, Finset.filter_insert, Finset.filter_singleton,
      Finset.card_insert_of_not_mem] <;> ring
  exact Or.inl True.intro

theorem direct_raw_product_from_clipped_and_defect
    (m z U c : Fin 4→ℝ) (live : Fin 4→Bool) (p b d : ℝ) (hp : 0≤p)
    (hU : ∀ j,0≤U j) (hEmpty : ∀ j,live j=false→m j=0 ∧ z j=0)
    (hM : ∀ j,live j=true→|min (m j) (U j)-p|≤b)
    (hZ : ∀ j,live j=true→|min (z j) (U j)-p|≤b)
    (hc : ∀ j,live j=true→|m j-z j|≤c j)
    (hd : |fourRimClipDefect m U p-fourRimClipDefect z U p|≤d) :
    |(∏ j,(m j-p))-(∏ j,(z j-p))|≤
      p^(4-liveRimCount live)*b^(liveRimCount live-1)*
        (∑ j,if live j then c j else 0)+d := by
  let w : Fin 4→ℝ := fun j=>if live j then b else p
  let t : Fin 4→ℝ := fun j=>if live j then c j else 0
  have hm (j : Fin 4) : |min (m j) (U j)-p|≤w j := by
    cases h : live j
    · simp [w,h,(hEmpty j h).1,min_eq_left (hU j),abs_of_nonneg hp]
    · simpa [w,h] using hM j h
  have hz (j : Fin 4) : |min (z j) (U j)-p|≤w j := by
    cases h : live j
    · simp [w,h,(hEmpty j h).2,min_eq_left (hU j),abs_of_nonneg hp]
    · simpa [w,h] using hZ j h
  have hdiff (j : Fin 4) :
      |(min (m j) (U j)-p)-(min (z j) (U j)-p)|≤t j := by
    rw [sub_sub_sub_cancel_right]
    cases h : live j
    · simp [t,h,(hEmpty j h).1,(hEmpty j h).2]
    · simpa [t,h] using (min_fixed_abs_difference (m j) (z j) (U j)).trans (hc j h)
  have hC := independent_rim_fin_four_telescope _ _ w t hm hz hdiff
  rw [clipped_four_rim_coefficients c live p b] at hC
  rw [show (∏ j,(m j-p))-(∏ j,(z j-p))=
      ((∏ j,(min (m j) (U j)-p))-(∏ j,(min (z j) (U j)-p)))+
      (fourRimClipDefect m U p-fourRimClipDefect z U p) by
      unfold fourRimClipDefect; ring]
  exact (abs_add_le _ _).trans (add_le_add hC hd)

end
end JSP960.TrueFourCycle
