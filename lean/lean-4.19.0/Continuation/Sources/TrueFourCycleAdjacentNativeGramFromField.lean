module

-- Source-only: passive Gram and absolute rows on the *same* actual accepted-prefix host.
public import TrueFourCycleAdjacentNativeGram
public import TrueFourCyclePrefixSignedGradientNative
public import TrueFourCyclePrefixCenterScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

def adjacentNativePrivateAdjacency (n : ℕ) (g : Graph) (m : CutEdge g→ℝ)
    (x y : Fin n) : ℝ :=
  if h : x≠y ∧ canonicalEdge x.val y.val∈g.toFinset then m ⟨_,h.2⟩ else 0

set_option maxHeartbeats 2500000 in
theorem native_adjacent_gram_of_common_edge_field {N r i : ℕ} {a : ℝ} {g : Graph}
    (hN : 12≤N) (hg : degreeGateStrongPrefix N r a i g) (m : CutEdge g→ℝ) (c δ : ℝ) :
    let p := sharedBFLp N i
    let h := sharedBFLD N i
    let R := degreeGateModelQ h 1
    let ε := nativeDegreeMovingStripe N i+2*(N:ℝ)^(-canonicalBFLError)+1/N
    0≤δ → δ≤1 → ε≤1 → |c/R-p|≤δ*p →
    (∀ e,|m e-R|≤R*δ) →
    let B := signedCenter (adjacentNativePrivateAdjacency N g m) c
    (∀ x,B x x=0) ∧
    (∀ x y,x≠y→(∑ z,|B x z*B z y|)≤28) ∧
    (∀ x y,x≠y→|∑ z,B x z*B z y|≤28*δ+3*ε+2*p/h) ∧
    (∀ x y z,|B x z*B z y|≤16/h) := by
  intro p h R ε hδ hδ₁ hε hShift hM B
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hp : 0<p := native_degree_grid_p_pos hN hi
  have hp1 : p≤1 := by
    unfold p sharedBFLp bflNoiseDensity
    have hchoose : (0:ℝ)<(N.choose 2:ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2≤N by omega)
    apply (div_le_iff₀ hchoose).2
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨hh,_,_,hζ,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hζ0 : 0≤nativeDegreeMovingStripe N i := (one_div_pos.mpr (Real.sqrt_pos.mpr hh0)).le.trans hζ
  have hR : 0<R := by unfold R degreeGateModelQ; positivity
  have hRA : R*√h≤1 := by
    have h' := degree_gate_model_q_le_inverse_sqrt hh0
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hh0)).mp (by simpa [one_div] using h')
  have hRSq : R^2*h≤1 := by
    have H := pow_le_pow_left₀ (mul_nonneg hR.le (Real.sqrt_nonneg h)) hRA 2
    rwa [mul_pow,Real.sq_sqrt hh0.le,one_pow] at H
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hCG : Canonical g := fun e he=>(hGeo e he).1
  have hV : ∀ e∈g,e.2<N := fun e he=>(hGeo e he).2
  have hD (x : Fin N) : |(degree g x.val:ℝ)-((N:ℝ)-1)*p|≤ε*(N:ℝ)*p := by
    have hB : |(degree g x.val:ℝ)-(N:ℝ)*p|≤ 2*(N:ℝ)^(-canonicalBFLError)*((N:ℝ)*p) :=
      (lt_of_not_ge (fun H => hg.1.1.2.2 ⟨x.val,mem_range.mpr x.isLt,hi,H⟩)).le
    have hEq : (degree g x.val:ℝ)-((N:ℝ)-1)*p = ((degree g x.val:ℝ)-(N:ℝ)*p)+p := by ring
    rw [hEq]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg hp.le]
    calc
      _ ≤ 2*(N:ℝ)^(-canonicalBFLError)*((N:ℝ)*p)+p := add_le_add_left hB p
      _ ≤ ε*(N:ℝ)*p := by
        have H : (1/(N:ℝ))*(N:ℝ)*p=p := by field_simp
        dsimp [ε]
        nlinarith only [H, mul_nonneg (mul_nonneg hζ0 hn0.le) hp.le]
  have hRaw (x y : Fin N) (hxy : x≠y) :
      |signedSquare (prefixAdjacency g) x y-h|≤ε*h := by
    rw [prefixAdjacency_square g hxy]
    have H : |((allPairWedges (physicalCompleteOffers N) g (canonicalEdge x.val y.val)).card:ℝ)-h|
        ≤nativeDegreeMovingStripe N i*h :=
      le_of_not_gt (fun hh=>hg.2 (Or.inl ⟨x,y,hxy,hh⟩))
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0≤2*(N:ℝ)^(-canonicalBFLError)+1/(N:ℝ) by positivity]) hh0.le)
  have hRow (x : Fin N) : (∑ y,prefixAdjacency g x y)≤2*(N:ℝ)*p := by
    rw [prefixAdjacency_row g hND hCG hV x]
    nlinarith only [(abs_le.mp (hD x)).2,mul_le_of_le_one_left (mul_nonneg hn0.le hp.le) hε,hp.le]
  have hCode (x y : Fin N) (hxy : x≠y) :
      signedSquare (prefixAdjacency g) x y≤2*h := by
    nlinarith only [(abs_le.mp (hRaw x y hxy)).2,mul_le_of_le_one_left hh0.le hε]
  have hCent (x y : Fin N) (hxy : x≠y) :
      |signedSquare (signedCenter (prefixAdjacency g) p) x y|≤3*ε*h+2*p := by
    have hRight : (∑ z,prefixAdjacency g z y)=(degree g y.val:ℝ) := by
      simp_rw [prefixAdjacency_symm g _ y]
      exact prefixAdjacency_row g hND hCG hV y
    simpa [h,p,sharedBFLD,mul_assoc] using signedSquare_centered_offdiag
      (prefixAdjacency g) p hxy hp.le (by simpa [h,sharedBFLD,mul_assoc] using hRaw x y hxy)
      (by simpa [prefixAdjacency_row g hND hCG hV x] using hD x)
      (by simpa [hRight] using hD y) (by unfold prefixAdjacency; split <;> norm_num)
  let P (x y : Fin N) := adjacentNativePrivateAdjacency N g m x y/R
  let W := signedCenter P (c/R)
  have hP (x y : Fin N) : |P x y-prefixAdjacency g x y|≤δ*prefixAdjacency g x y := by
    by_cases hxy : x=y
    · subst y; simp [P,adjacentNativePrivateAdjacency,prefixAdjacency]
    · by_cases he : canonicalEdge x.val y.val∈g
      · let e : CutEdge g := ⟨_,List.mem_toFinset.mpr he⟩
        have he' : canonicalEdge x.val y.val∈g.toFinset := e.property
        have hEdge : x ≠ y ∧ canonicalEdge x.val y.val ∈ g.toFinset := ⟨hxy, he'⟩
        have hP' : P x y=m e/R := by simp only [P,adjacentNativePrivateAdjacency,dite_eq_left hEdge,e]
        rw [hP',show prefixAdjacency g x y=1 from ite_eq_left ⟨hxy,he⟩,mul_one,
          ←div_self hR.ne',←sub_div,abs_div,abs_of_pos hR]
        exact (div_le_iff₀ hR).mpr ((hM e).trans_eq (mul_comm _ _))
      · have he' : canonicalEdge x.val y.val∉g.toFinset := fun hh=>he (List.mem_toFinset.mp hh)
        simp [P,adjacentNativePrivateAdjacency,prefixAdjacency,hxy,he]
  have hW (x y : Fin N) : |W x y-signedCenter (prefixAdjacency g) p x y|≤δ*(prefixAdjacency g x y+p) := by
    by_cases hxy : x=y
    · subst y
      simp [W,P,signedCenter,adjacentNativePrivateAdjacency,prefixAdjacency,hδ,hp.le,mul_nonneg]
    · have H : W x y-signedCenter (prefixAdjacency g) p x y =
        (P x y-prefixAdjacency g x y)-(c/R-p) := by simp only [W,signedCenter,ite_eq_right hxy,sub_zero]; ring
      rw [H]
      exact (abs_sub _ _).trans ((add_le_add (hP x y) hShift).trans_eq (mul_add _ _ _).symm)
  have hB : (fun x y=>R*W x y)=B := by
    funext x y
    by_cases hxy : x=y
    · subst y; simp [W,P,B,signedCenter,adjacentNativePrivateAdjacency]
    · simp only [W,B,signedCenter,ite_eq_right hxy,sub_zero,P,mul_sub]
      field_simp [hR.ne']
  refine ⟨fun x=>by simp [B,signedCenter,adjacentNativePrivateAdjacency],?_⟩
  rw [←hB]
  exact prefix_adjacent_weighted_passive_controls g W hp.le hp1 hδ hδ₁ rfl hh0
    hR.le hRSq hW hRow hCode hCent

#print axioms native_adjacent_gram_of_common_edge_field
end
end JSP960.TrueFourCycle
