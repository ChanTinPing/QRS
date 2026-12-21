module

public import TrueFourCycleIndependentOffFreshMixedRelativeGuarded
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Matrix Topology
noncomputable section

theorem off_fresh_normalized_link_pow_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (A : I→I→Prop) (h : ℝ) (hh : 0<h) :
    ∀ m x y,0≤((offFreshNormalizedLink A h)^m) x y := by
  intro m
  induction m with
  | zero => intro x y; simp only [pow_zero,Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro x y
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro z _
    refine mul_nonneg (ih x z) ?_
    unfold offFreshNormalizedLink
    split_ifs <;> positivity

/-- The actual accepted-prefix physical link supplies the two
matrix inputs in the endpoint count. Numeric conditions specify
a finite allowed walk horizon and fixed mixing power, without
assuming a fresh path law or an asymptotic static model. -/
theorem off_fresh_deep_native_endpoint_relative :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
    let h := sharedBFLD N i
    let δ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
    let q := (N:ℝ)^(-offDeepA)+(N:ℝ)^(-(offDeepA/(8*((2^(offDeepJ+1):ℕ):ℝ))))
    ∀ (u : GraphVertex G) (x y : effectivePhysicalSpoke G u) (R k m : ℕ)
      (F : Finset (effectivePhysicalSpoke G u)),
      let D := (Fintype.card (effectivePhysicalSpoke G u):ℝ)
      let θ := 2*(R:ℝ)*δ
      let η := offFreshMixedRelativeError D q δ R k
      let Δ := θ+η+θ*η
      0≤δ → δ≤1 → (R:ℝ)*δ≤1/2 → η≤1 → Δ≤1 →
      2*(k+1) ≤ m → m≤R →
      |((offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) m x y F).card:ℝ)-
        h^m/D| ≤
      (Δ+4*((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)+(F.card:ℝ))/h)*(h^m/D) := by
  filter_upwards [off_fresh_deep_actual_spoke_spectral,eventually_ge_atTop (12:ℕ)] with N hSpec hN
  intro i G hG h δ q u x y R k m F D θ η Δ hδ hδ1 hR hη hΔ hM hm
  let A := offFreshSpokePhysicalLink G u
  let B := offFreshNormalizedLink A h
  have hB : B=effectivePhysicalLink G u h := off_fresh_normalized_spoke_link_eq G u h
  have hStripe := hG.1.2
  have hGeo := complete_accepted_geometry hG.1.1.2.1
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo.2.2 e (List.mem_toFinset.mp he)).1
  have hBounds (e : Edge) (he : e∈G) : e.2<N := (hGeo.2.2 e he).2
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hD0 := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hStripe.1
  have hh : 0<h := by rw [hEq]; exact (Real.rpow_pos_of_pos hNpos _).trans_le hD0.2.2.1
  have hDp : 0<D := by
    have hPos : 0<Fintype.card (effectivePhysicalSpoke G u) := Fintype.card_pos_iff.mpr ⟨x⟩
    change (0:ℝ)<(Fintype.card (effectivePhysicalSpoke G u):ℝ)
    exact_mod_cast hPos
  have hq : 0≤q := by unfold q; positivity
  have hP := off_fresh_normalized_link_pow_nonneg A h hh
  have hRows : ∀ e, |(∑ f,B e f)-1|≤δ := by
    rw [hB]
    exact off_fresh_portable_actual_link_row_error G u hN (by norm_num [offDeepM])
      (by norm_num [offDeepEta]) (by norm_num [offDeepEta]) (by norm_num [offDeepM,offDeepEta])
      hStripe hSort hBounds
  have hSpec' : ∀ f, vectorTwoNorm ((B-flatLinkMatrix) *ᵥ f)≤q*vectorTwoNorm f := by
    rw [hB]
    exact hSpec i G hG u
  have hSym (e f : effectivePhysicalSpoke G u) : B e f=B f e := by
    rw [hB]
    exact off_fresh_physical_link_is_symmetric G u h e f
  have hkR : k≤R := by omega
  have hMixed := off_fresh_link_fixed_relative_guarded B δ q hδ hδ1 hq R k hR hkR
    D rfl hDp hSym hP hRows hSpec'
  have hVol := off_fresh_finite_link_row_volume B δ hδ hδ1 R hR hP hRows
  have hθ : 0≤θ := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg R)) hδ
  have hη0 : 0≤η := by
    unfold η offFreshMixedRelativeError
    exact add_nonneg (add_nonneg (mul_nonneg hDp.le (pow_nonneg hq _)) hθ)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by norm_num))
        (mul_nonneg hδ (pow_nonneg (by norm_num) _)))
  have hLong (t : ℕ) (ht : k+1≤t) (htR : t≤R) (v w : effectivePhysicalSpoke G u) :
      |(B^t) v w-D⁻¹|≤Δ/D :=
    off_fresh_link_relative_propagate_finite B D θ η hDp hθ hη0 hη
      (k+1) t R ht htR hP hVol hMixed v w
  have hShort := off_fresh_link_short_power_finite B h 2 hh R hP
    (fun v w=>by
      unfold B offFreshNormalizedLink
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr hh.le)
    (fun t ht v=>by have hv := (abs_le.mp (hVol t ht v)).2; linarith only [hv,hR])
  have hL (t : ℕ) (ht : k+1≤t) (htR : t≤R) (v w : effectivePhysicalSpoke G u) :
      (B^t) v w≤2/D := by
    have hv := (abs_le.mp (hLong t ht htR v w)).2
    have hD' : Δ/D≤1/D := div_le_div_of_nonneg_right hΔ hDp.le
    rw [show (2:ℝ)/D=D⁻¹+1/D by ring]
    linarith only [hv,hD']
  have hMain := off_fresh_actual_simple_endpoint_relative A h D 2 Δ hh hDp (by norm_num)
    m R (k+1) hM hm x y F hP hShort hL (hLong m (by omega) hm x y)
  refine hMain.trans_eq ?_
  ring

#print axioms off_fresh_deep_native_endpoint_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
