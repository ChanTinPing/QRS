module

public import TrueFourCyclePrefixSignedGradientField
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

def nativePrefixGradientField (N : ℕ) (g : Graph) (base : Offer) (u v : Fin N) : ℝ :=
  if u=v then 0 else degreeGatePhysicalRootPay clockMeasure
    (canonicalEdge u.val v.val).1 (canonicalEdge u.val v.val).2 base (physicalCompleteOffers N) g

set_option maxHeartbeats 2200000 in
theorem native_prefix_gradient_bound {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let p := sharedBFLp N i
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let R := degreeGateModelQ h 1
      let ε := ζ + 2*(N:ℝ)^(-canonicalBFLError) + 1/N
      ∀ (δ c : ℝ), 1000*((N:ℝ)^v)^3*ζ≤δ → δ≤1 → ε≤1 →
        0≤c → |c/R-p|≤δ*p → ∀ (base : Offer) (u w : Fin N),
      |signedGradient (signedCenter (nativePrefixGradientField N g base) c) u w| ≤
        12^4*√(N:ℝ)*(3*ε+28*δ+(14+2*p)/h) := by
  filter_upwards [prefix_root_pay_uniform_of_native_guard ha haε hv hvε,eventually_ge_atTop (12:ℕ)]
    with N hRoot hN
  intro k i g hg p h ζ R ε δ c hδ hδ1 hε hc hShift base u w
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hpos := native_degree_grid_p_pos hN hi
  have hp : 0<p := hpos
  have hp1 : p≤1 := by
    unfold p sharedBFLp bflNoiseDensity
    have hchoose : (0:ℝ)<(N.choose 2:ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2≤N by omega)
    apply (div_le_iff₀ hchoose).2
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨hh,_,hInv,hz,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hz0 : 0≤ζ := (one_div_pos.mpr (Real.sqrt_pos.mpr hh0)).le.trans hz
  have hδ0 : 0≤δ := (show 0≤1000*((N:ℝ)^v)^3*ζ by positivity).trans hδ
  have hε0 : 0≤ε := by dsimp [ε]; positivity
  have hR : 0<R := by unfold R degreeGateModelQ; positivity
  have hRA : R*√h≤1 := by
    have h := degree_gate_model_q_le_inverse_sqrt hh0
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hh0)).mp (by simpa [one_div] using h)
  have hNH : √(N:ℝ)*√h=(N:ℝ)*p := by
    have hde : h=(N:ℝ)*p^2 := rfl
    rw [hde,Real.sqrt_mul hn0.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hn0.le]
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
  have hM0 (x y : Fin N) : 0≤M x y := by
    have ha : 0≤prefixAdjacency g x y := by unfold prefixAdjacency; split <;> norm_num
    nlinarith only [(abs_le.mp (hM x y)).1,mul_le_of_le_one_left ha hδ1]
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
  have hGrad := prefixAdjacency_literal_weighted_gradient g M hp.le hp1 (div_nonneg hc hR.le)
    hδ0 hδ1 hε0 (Real.one_le_sqrt.mpr hn1) (Real.one_le_sqrt.mpr hh)
    (Real.sq_sqrt hh0.le) hNH hR.le hRA hM0 hM hShift hRow hCode hCent u w
  have hField : (fun x y=>R*M x y)=nativePrefixGradientField N g base := by
    funext x y
    dsimp [M]
    field_simp [hR.ne']
  have hcField : R*(c/R)=c := by field_simp [hR.ne']
  rw [hField,hcField,Real.sq_sqrt hh0.le] at hGrad
  exact hGrad

#print axioms native_prefix_gradient_bound
end
end JSP960.TrueFourCycle
