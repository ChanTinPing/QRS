module

-- Source-only: satisfy the numeric private occupied-mask bill on the shared old cutoff.
public import TrueFourCycleAdjacentOpenOccupiedMaskBill
public import TrueFourCyclePrefixSignedGradientPhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem adjacent_open_private_occupied_profile_counts {n : ℕ}
    (g : Graph) (w : AdjacentWedgeKey n) (B : Fin n→Fin n→ℝ)
    (hc : Canonical g) (hnd : g.Nodup) (hBounds : ∀ e∈g,e.2<n)
    {β c D₀ D₂ : ℝ} (hβ : 0≤β) (hc₀ : 0≤c)
    (hEntry : ∀ x y,|B x y|≤c+(if edge x.val y.val∈g then β else 0))
    (hDeg : (degree g w.v.val:ℝ)≤D₀)
    (hPair : ∀ x : Fin n,x≠w.v → signedSquare (prefixAdjacency g) w.v x≤D₂)
    (J : ℕ) (hTriple : ∀ r : Fin 3↪Fin n,(tripleNeighbourFinset g r).card≤J) :
    (∑ z : Fin n,if edge w.v.val z.val∈g then |B w.c z*B z w.a| else 0) ≤
      c^2*D₀+2*c*β*D₂+β^2*(J:ℝ) := by
  have hInd (a z : Fin n) : prefixAdjacency g a z=(if edge a.val z.val∈g then 1 else 0) := by
    exact prefix_adjacent_host_edge_indicator g hc a z
  have hN :
      ((univ.filter (fun z : Fin n=>edge w.v.val z.val∈g)).card:ℝ)≤D₀ := by
    have h := prefixAdjacency_row g hnd hc hBounds w.v
    simp_rw [hInd] at h
    rw [←sum_filter] at h
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h.le.trans hDeg
  have hD₂ (u : Fin n) (hu : u=w.a ∨ u=w.c) :
      ((univ.filter (fun z : Fin n=>edge w.v.val z.val∈g ∧ edge u.val z.val∈g)).card:ℝ)≤D₂ := by
    have hUV : u≠w.v := by
      rcases hu with h|h
      · exact h.symm ▸ Ne.symm w.property.1
      · exact h.symm ▸ Ne.symm w.property.2.1
    have h := hPair u hUV
    unfold signedSquare at h
    have hProd (z : Fin n) :
        prefixAdjacency g w.v z*prefixAdjacency g z u =
          (if edge w.v.val z.val∈g ∧ edge u.val z.val∈g then 1 else 0) := by
      rw [prefixAdjacency_symm g z u,hInd,hInd]
      by_cases hx : edge w.v.val z.val∈g <;> by_cases hy : edge u.val z.val∈g <;> simp [hx,hy]
    simp_rw [hProd] at h
    rw [←sum_filter] at h
    simpa using h
  exact adjacent_open_private_occupied_mask_bill g w B hβ hc₀ hEntry hN hD₂ J hTriple

/-- Numerical same-cut bound, using n p²=D. A private occupied mask
therefore costs O(p + D⁻¹), not its entire degree times a crude cap. -/
theorem adjacent_open_private_occupied_numeric {N D p c β D₀ D₂ : ℝ}
    (hN : 0<N) (hD : 0<D) (hp : 0≤p) (hE : D=N*p^2)
    (hc : 0≤c ∧ c≤1/Real.sqrt N) (hβ : 0≤β ∧ β≤2/Real.sqrt D)
    (h₀ : D₀≤2*N*p) (h₂ : D₂≤2*D) :
    c^2*D₀+2*c*β*D₂+β^2*20 ≤ 10*p+80/D := by
  have hn : 0<Real.sqrt N := Real.sqrt_pos.2 hN
  have hd : 0<Real.sqrt D := Real.sqrt_pos.2 hD
  have hSn := Real.sq_sqrt hN.le
  have hSd := Real.sq_sqrt hD.le
  have hSD : Real.sqrt D=Real.sqrt N*p := by
    rw [hE,Real.sqrt_mul hN.le,Real.sqrt_sq_eq_abs,abs_of_nonneg hp]
  have hc₂ : c^2≤(1/Real.sqrt N)^2 :=
    pow_le_pow_left₀ hc.1 hc.2 2
  have hb₂ : β^2≤(2/Real.sqrt D)^2 :=
    pow_le_pow_left₀ hβ.1 hβ.2 2
  have hOne : c^2*D₀≤2*p := by
    refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg c)).trans ?_
    refine (mul_le_mul_of_nonneg_right hc₂ (by positivity : 0≤2*N*p)).trans_eq ?_
    rw [←hSn]
    field_simp [hn.ne']
    ring
  have hTwo : 2*c*β*D₂≤8*p := by
    rw [mul_assoc 2 c β]
    refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num) (mul_nonneg hc.1 hβ.1))).trans ?_
    have h := mul_le_mul hc.2 hβ.2 hβ.1 (by positivity : 0≤1/Real.sqrt N)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
      (by positivity : 0≤2*D)).trans_eq ?_
    rw [←hSd,show p=Real.sqrt D/Real.sqrt N from (eq_div_iff hn.ne').2
      (hSD.trans (mul_comm _ _)).symm]
    field_simp [hn.ne',hd.ne']
    ring_nf
    rw [hSd]
    ring
  have hThree : β^2*20≤80/D := by
    refine (mul_le_mul_of_nonneg_right hb₂ (by norm_num : (0:ℝ)≤20)).trans_eq ?_
    rw [←hSd]
    field_simp [hd.ne']
    ring
  linarith only [hOne,hTwo,hThree]

#print axioms adjacent_open_private_occupied_numeric
#print axioms adjacent_open_private_occupied_profile_counts
end
end JSP960.TrueFourCycle
