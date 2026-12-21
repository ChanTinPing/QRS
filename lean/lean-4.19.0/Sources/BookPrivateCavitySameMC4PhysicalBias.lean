module

public import BookPrivateCavitySameMC4SpectralError
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalFullColor (A : V→V→Bool) : ℝ :=
  let p := observedDensity A
  orderedColorKernel (edgeWeight A)
    (fun u v x y => exteriorCodegree (edgeWeight A) u v x y-((Fintype.card V:ℝ)-4)*p^2)/4

theorem physical_color_scaled_error (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (hn : 2≤Fintype.card V)
    (d K L e : ℝ) (hd : 1≤d) (hn' : (Fintype.card V:ℝ)=d^2) (hL : 0≤L) (he : 0≤e)
    (h : let p := observedDensity A
      let D := ((Fintype.card V:ℝ)-1)*p
      1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ D≤L*d ∧
      (∑ u,(degreeDelta A D u)^2)≤L*d^3 ∧ (∀ u,observedDegree A u≤L*d) ∧
      (∑ u,(centeredDegreeApply A p D u)^2)≤(e*d)^2*(∑ u,(degreeDelta A D u)^2)) :
    |physicalFullColor A-4*((Fintype.card V:ℝ)-3)*signedC4 (centeredAdjacency A (observedDensity A))|/d^5
       ≤ (L+6)*(L*e+L*e^2+L^2/d)+(L*(L+5*K+23)+(K+30)*L^2)/d := by
  let p := observedDensity A
  let D := ((Fintype.card V:ℝ)-1)*p
  let U := ∑ u,(degreeDelta A D u)^2
  let η := L*e+L*e^2+L^2/d
  change 1≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤K ∧ D≤L*d ∧ U≤L*d^3 ∧
    (∀ u,observedDegree A u≤L*d) ∧ (∑ u,(centeredDegreeApply A p D u)^2)≤(e*d)^2*U at h
  obtain ⟨hD,hp₀,hp₁,hK,hDmax,hU,hΔ,hOp⟩ := h
  have hDsum : (∑ x,degreeDelta A D x)=0 := observedDegree_centered_zero A hn
  have hd₀ : 0<d := by linarith
  have hη₁ : L*e≤η := by
    unfold η
    nlinarith only [mul_nonneg hL (sq_nonneg e),div_nonneg (sq_nonneg L) hd₀.le]
  have hη₂ : (L*e^2+L^2/d)/2≤η := by
    unfold η
    nlinarith [mul_nonneg hL he, mul_nonneg hL (sq_nonneg e),div_nonneg (sq_nonneg L) hd₀.le]
  obtain ⟨hQ,hR⟩ := centeredDegree_spectral_pair A p D (e*d) (L*d) hS hDsum
    (mul_nonneg he hd₀.le) hΔ hOp
  have hQ' : |degreeQuad A D|≤η*d^4 := by
    calc
      _ ≤ (e*d)*(L*d^3) := hQ.trans (mul_le_mul_of_nonneg_left hU (by positivity))
      _ = (L*e)*d^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη₁ (by positivity)
  have hR' : |degreeRemainder A D|≤η*d^5 := by
    calc
      _ ≤ (((e*d)^2+L*d)*(L*d^3))/2 := hR.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU (by positivity)) (by norm_num))
      _ = ((L*e^2+L^2/d)/2)*d^5 := by field_simp [hd₀.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hη₂ (by positivity)
  have hb := physical_color_C4_exact_cancellation A hZ hS hT hn
  change physicalFullColor A-4*((Fintype.card V:ℝ)-3)*signedC4 (centeredAdjacency A p)=
    c4StaticBias (Fintype.card V:ℝ) p D U (degreeQuad A D) (degreeRemainder A D) at hb
  rw [hb,hn']
  exact c4StaticBias_scaled_bound d p D U _ _ K L η hd hD hp₀ hp₁ hK hL hDmax
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hU hQ' hR'

end JSP960.BookPrivateCavity.SameM
