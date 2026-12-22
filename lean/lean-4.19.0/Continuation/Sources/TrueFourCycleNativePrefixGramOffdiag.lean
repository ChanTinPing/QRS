module

public import TrueFourCyclePrefixSignedGradientNative
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Read the signed Gram estimates on the same terminal private field and
forecast center used by the native gradient. -/
theorem native_prefix_gram_offdiag_bound {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let p := sharedBFLp N i
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let R := degreeGateModelQ h 1
      let ε := ζ + 2*(N:ℝ)^(-canonicalBFLError) + 1/N
      ∀ (δ c : ℝ), 1000*((N:ℝ)^v)^3*ζ≤δ → δ≤1 → ε≤1 →
        0≤c → |c/R-p|≤δ*p → ∀ (base : Offer) (u w : Fin N),u≠w →
      |signedSquare (signedCenter (nativePrefixGradientField N g base) c) u w|≤
        3*ε+28*δ+2*p/h := by
  filter_upwards [prefix_root_pay_uniform_of_native_guard ha haε hv hvε,eventually_ge_atTop (12:ℕ)]
    with N hRoot hN
  intro k i g hg p h ζ R ε δ c hδ hδ1 hε _hc hShift base u w huw
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hpos := native_degree_grid_p_pos hN hi
  have hp : 0<p := hpos
  obtain ⟨hh,_,_,hz,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hz0 : 0≤ζ := (one_div_pos.mpr (Real.sqrt_pos.mpr hh0)).le.trans hz
  have hδ0 : 0≤δ := (show 0≤1000*((N:ℝ)^v)^3*ζ by positivity).trans hδ
  have hR : 0<R := by unfold R degreeGateModelQ; positivity
  have hRA : R*√h≤1 := by
    have h := degree_gate_model_q_le_inverse_sqrt hh0
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hh0)).mp (by simpa [one_div] using h)
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hC : Canonical g := fun e he=>(hGeo e he).1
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
        nlinarith only [H, mul_nonneg (mul_nonneg hz0 hn0.le) hp.le]
  have hRaw (x y : Fin N) (hxy : x≠y) :
      |signedSquare (prefixAdjacency g) x y-h|≤ε*h := by
    rw [prefixAdjacency_square g hxy]
    have H : |((allPairWedges (physicalCompleteOffers N) g (canonicalEdge x.val y.val)).card:ℝ)-h|≤ζ*h :=
      le_of_not_gt (fun hh=>hg.2 (Or.inl ⟨x,y,hxy,hh⟩))
    exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0≤2*(N:ℝ)^(-canonicalBFLError)+1/(N:ℝ) by positivity]) hh0.le)
  let M := fun x y => nativePrefixGradientField N g base x y / R
  have hM (x y : Fin N) : |M x y-prefixAdjacency g x y|≤δ*prefixAdjacency g x y := by
    by_cases hxy : x=y
    · subst y; simp [M,nativePrefixGradientField,prefixAdjacency]
    by_cases he : canonicalEdge x.val y.val∈g
    · let e := canonicalEdge x.val y.val
      have hPay := hRoot k i g hg base e (List.mem_toFinset.mpr he)
      have hPay' : |nativePrefixGradientField N g base x y-R|≤R*(1000*((N:ℝ)^v)^3*ζ) := by
        simpa [nativePrefixGradientField,hxy,e,R,h,ζ] using hPay
      -- The physical field only inserts the zero diagonal.
      rw [show M x y-prefixAdjacency g x y = (nativePrefixGradientField N g base x y-R)/R by
        simp [M,prefixAdjacency,hxy,he,sub_div,hR.ne']]
      rw [abs_div,abs_of_pos hR]
      apply (div_le_iff₀ hR).2
      rw [show prefixAdjacency g x y=1 from ite_eq_left ⟨hxy,he⟩,mul_one]
      exact hPay'.trans ((mul_le_mul_of_nonneg_left hδ hR.le).trans_eq (mul_comm _ _))
    · have he' : canonicalEdge (canonicalEdge x.val y.val).1 (canonicalEdge x.val y.val).2∉g := by
        simpa [canonicalEdge] using he
      simp [M,nativePrefixGradientField,prefixAdjacency,hxy,he,degreeGatePhysicalRootPay,he']
  have hRow (x : Fin N) : (∑ y, prefixAdjacency g x y)≤2*(N:ℝ)*p := by
    rw [prefixAdjacency_row g hND hC hV x]
    nlinarith only [(abs_le.mp (hD x)).2,mul_le_of_le_one_left (mul_nonneg hn0.le hp.le) hε,hp.le]
  have hCode (x y : Fin N) (hxy : x≠y) :
      signedSquare (prefixAdjacency g) x y≤2*(N:ℝ)*p^2 := by
    have H : 2*(N:ℝ)*p^2=2*h := by
      rw [show h=(N:ℝ)*p^2 by rfl]
      ring
    rw [H]
    nlinarith only [(abs_le.mp (hRaw x y hxy)).2,mul_le_of_le_one_left hh0.le hε]
  have hCent (x y : Fin N) (hxy : x≠y) :
      |signedSquare (signedCenter (prefixAdjacency g) p) x y|≤3*ε*(√h)^2+2*p := by
    rw [Real.sq_sqrt hh0.le]
    have hRowD (x : Fin N) := hD x
    have hRight : (∑ z, prefixAdjacency g z y)=(degree g y.val:ℝ) := by
      simp_rw [prefixAdjacency_symm g _ y]
      exact prefixAdjacency_row g hND hC hV y
    simpa [h,p,sharedBFLD,mul_assoc] using signedSquare_centered_offdiag
      (prefixAdjacency g) p hxy hp.le (by simpa [h,sharedBFLD,mul_assoc] using hRaw x y hxy)
      (by simpa [prefixAdjacency_row g hND hC hV x] using hD x)
      (by simpa [hRight] using hD y) (by unfold prefixAdjacency; split <;> norm_num)
  let W := signedCenter M (c/R)
  have hWeight (x y : Fin N) :
      |W x y-signedCenter (prefixAdjacency g) p x y|≤δ*(prefixAdjacency g x y+p) := by
    by_cases hxy : x=y
    · subst y
      simpa [W,signedCenter,prefixAdjacency,M,nativePrefixGradientField] using mul_nonneg hδ0 hp.le
    · have hExpand :
          W x y-signedCenter (prefixAdjacency g) p x y =
            (M x y-prefixAdjacency g x y)-(c/R-p) := by
        simp only [W,signedCenter,ite_eq_right hxy,sub_zero]
        ring
      rw [hExpand]
      exact (abs_sub _ _).trans ((add_le_add (hM x y) hShift).trans_eq (by ring))
  have hCol : (∑ x,prefixAdjacency g x w)≤2*(N:ℝ)*p := by
    simp_rw [prefixAdjacency_symm g _ w]
    exact hRow w
  have hDelta := prefixAdjacency_perturbed_square g W hp.le hδ0 hδ1 hWeight
    (hCode u w huw) (hRow u) hCol
  have hBudget : 4*δ*(2*(N:ℝ)*p^2+2*p*(2*(N:ℝ)*p)+(N:ℝ)*p^2)=28*δ*h := by
    change _ = 28*δ*((N:ℝ)*p^2)
    ring
  rw [hBudget] at hDelta
  have hOff : |signedSquare W u w|≤(3*ε+28*δ)*h+2*p := by
    have hTri := abs_sub_le (signedSquare W u w)
      (signedSquare (signedCenter (prefixAdjacency g) p) u w) 0
    simp only [sub_zero] at hTri
    have hC := hCent u w huw
    rw [Real.sq_sqrt hh0.le] at hC
    linarith only [hDelta,hTri,hC]
  have hH : R^2*h≤1 := by
    have hSq := (sq_le_sq₀ (mul_nonneg hR.le (Real.sqrt_nonneg h)) (by norm_num)).mpr hRA
    rw [mul_pow,Real.sq_sqrt hh0.le] at hSq
    simpa only [one_pow] using hSq
  have hField (x y : Fin N) : signedCenter (nativePrefixGradientField N g base) c x y=R*W x y := by
    by_cases hxy : x=y
    · subst y; simp [W,M,signedCenter,nativePrefixGradientField]
    · simp only [W,M,signedCenter,ite_eq_right hxy,sub_zero]
      field_simp [hR.ne']
  have hScale :
      signedSquare (signedCenter (nativePrefixGradientField N g base) c) u w =
        R^2*signedSquare W u w := by
    unfold signedSquare
    rw [mul_sum]
    exact sum_congr rfl (fun x _=>by rw [hField,hField]; ring)
  rw [hScale,abs_mul,abs_of_nonneg (sq_nonneg R)]
  refine (mul_le_mul_of_nonneg_left hOff (sq_nonneg R)).trans ?_
  have hCoe : (3*ε+28*δ)*h+2*p=(3*ε+28*δ+2*p/h)*h := by
    field_simp [hh0.ne']
  rw [hCoe,show R^2*((3*ε+28*δ+2*p/h)*h)=(3*ε+28*δ+2*p/h)*(R^2*h) by ring]
  exact mul_le_of_le_one_right (by positivity) hH

#print axioms native_prefix_gram_offdiag_bound
end
end JSP960.TrueFourCycle
