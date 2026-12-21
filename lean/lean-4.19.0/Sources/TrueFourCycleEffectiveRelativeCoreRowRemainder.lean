module

public import TrueFourCycleEffectiveRelativeCoreAbsorption
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

theorem effective_core_retained_triple_remainder
    {x y za zb zc Za Zb Zc : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y≤1)
    (ha : |za|≤x) (hb : |zb|≤x) (hc : |zc|≤x)
    (hA : |Za-za|≤y) (hB : |Zb-zb|≤y) (hC : |Zc-zc|≤y) :
    |(1+Za)*(1+Zb)*(1+Zc)-(1+za)-(zb+zc)|≤3*y+4*(x+y)^2 := by
  let p := x+y
  have hp : 0≤p := add_nonneg hx hy
  have hZa : |Za|≤p := by
    have h := (abs_add_le (Za-za) za).trans (add_le_add hA ha)
    unfold p
    rwa [sub_add_cancel,add_comm y x] at h
  have hZb : |Zb|≤p := by
    have h := (abs_add_le (Zb-zb) zb).trans (add_le_add hB hb)
    unfold p
    rwa [sub_add_cancel,add_comm y x] at h
  have hZc : |Zc|≤p := by
    have h := (abs_add_le (Zc-zc) zc).trans (add_le_add hC hc)
    unfold p
    rwa [sub_add_cancel,add_comm y x] at h
  have ha₁ : |Za*Zb|≤p^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hZa hZb (abs_nonneg _) hp
  have ha₂ : |Za*Zc|≤p^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hZa hZc (abs_nonneg _) hp
  have ha₃ : |Zb*Zc|≤p^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hZb hZc (abs_nonneg _) hp
  have ha₄ : |Za*Zb*Zc|≤p^2 := by
    rw [abs_mul]
    exact (mul_le_mul ha₁ hZc (abs_nonneg _) (sq_nonneg _)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxy (sq_nonneg p))
  have hR := (abs_add_le ((Za-za)+(Zb-zb)+(Zc-zc)) (Za*Zb+Za*Zc+Zb*Zc+Za*Zb*Zc)).trans
    (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC))
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha₁ ha₂)) ha₃)) ha₄)))
  convert hR using 1
  · congr 1; ring
  · unfold p; ring

theorem effective_core_removed_triple_remainder {x za zb zc : ℝ} {w : ℝ}
    (ha : |za|≤x) (hb : |zb|≤x) (hc : |zc|≤x) (hw : 0≤w) :
    |w*(1+za)-w*(-(zb+zc))-w|≤w*(3*x) := by
  rw [show w*(1+za)-w*(-(zb+zc))-w=w*(za+zb+zc) by ring,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc).trans_eq (by ring))) hw

#print axioms effective_core_retained_triple_remainder
end
end JSP960.TrueFourCycle

