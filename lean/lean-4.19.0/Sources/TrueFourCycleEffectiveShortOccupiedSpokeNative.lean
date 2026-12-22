module

public import TrueFourCycleEffectiveSignedPrefixSpokeCertificate
public import TrueFourCycleEffectiveShortOccupiedSpokeAmplitude
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators
noncomputable section

theorem effective_native_rim_entry_absolute (g : Graph) (u : GraphVertex g)
    {h : ℝ} (hh : 0<h) (θ : CutEdge g→ℝ→ℝ) (t : ℝ)
    (hθ : ∀ e,1/2≤θ e t ∧ θ e t≤2) (x y : effectivePhysicalSpoke g u) :
    |effectiveNativeRimMatrix g u h θ t x y|≤(2:ℝ)/h := by
  have hR : |effectivePhysicalRimRatio g u θ t x y|≤2 := by
    by_cases he : edge (offEndpoint u.1 x.1.1) (offEndpoint u.1 y.1.1) ∈ g.toFinset
    · simp only [effectivePhysicalRimRatio,dite_eq_left he]
      exact abs_le.mpr ⟨by linarith [(hθ ⟨_,he⟩).1],(hθ ⟨_,he⟩).2⟩
    · simp [effectivePhysicalRimRatio,he]
  unfold effectiveNativeRimMatrix
  rw [abs_mul]
  unfold effectivePhysicalLink
  split
  · rw [abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hh.le)).trans_eq
      (by rw [div_eq_mul_inv,mul_comm])
  · simp only [abs_zero,zero_mul]
    positivity

def effectiveNativeShortClosedSpokeAmplitude (g : Graph) (u : GraphVertex g)
    (h : ℝ) (θ : CutEdge g→ℝ→ℝ) {p q : ℕ}
    (x : Fin (p+q+3)→effectivePhysicalSpoke g u) (U V : ℝ) : ℝ :=
  let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
    (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
  let R := effectiveNativeRimMatrix g u h θ
  let L₀ := fun (i : Fin p) t=>W t (x ⟨i.1,by omega⟩) (x ⟨i.1+1,by omega⟩)
  let R₀ := fun (j : Fin q) t=>W t (x ⟨p+q+2-j.1,by omega⟩) (x ⟨p+q+1-j.1,by omega⟩)
  let l := fun t=>R t (x ⟨p,by omega⟩) (x ⟨p+1,by omega⟩)
  let r := fun t=>R t (x ⟨p+2,by omega⟩) (x ⟨p+1,by omega⟩)
  let m := fun s=>Real.exp (-s)*θ (x ⟨p+1,by omega⟩).1 s
  let K := fun z : ℝ×ℝ=>Real.exp z.1*Real.exp z.2*(m (max z.1 z.2)*(1-m (min z.1 z.2)))
  (-1:ℝ)^(p+q+2) * (∫ z in Icc 0 U ×ˢ Icc 0 V,
    effectiveArmOrderedConvolution L₀ z.1 U*l z.1*K z*r z.2*effectiveArmOrderedConvolution R₀ z.2 V)

set_option maxHeartbeats 3500000 in
theorem effective_native_short_closed_spoke_abs
    (g : Graph) (u : GraphVertex g) (T : Finset Offer) (hw : ∀ a∈T,Eligible g a)
    {h : ℝ} (hh : 0<h) {p q : ℕ} (x : Fin (p+q+3)→effectivePhysicalSpoke g u)
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V) (hUS : U≤degreeGateNormHorizon h) (hVS : V≤degreeGateNormHorizon h) :
    let C := physicalCatalog g T hw
    ∀ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    Filter.Tendsto (C.degreeGateParameterContinuousDepth τ) Filter.atTop (nhds M) →
    let S := degreeGateNormHorizon h
    let θ := fun e=>effectiveCavityPhaseRatio C τ M h S e
    (∀ e t,1/2≤θ e t ∧ θ e t≤2) →
    (∀ t i j,|effectiveWeightedLink (effectivePhysicalLink g u h)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t) i j|≤4/h) →
    |effectiveNativeShortClosedSpokeAmplitude g u h θ x U V|≤
      ((4/h)^(p+q+2)*2*(U^p/(p.factorial:ℝ))*(V^q/(q.factorial:ℝ)))*
        min (V*(Real.exp U-1)) (U*(Real.exp V-1)) := by
  intro C τ M hM S θ hθ hE
  have hθc (e) : Continuous (θ e) := effective_cavity_phase_ratio_continuous C τ M h S e
  have hR := effective_native_rim_matrix_continuous g u h θ hθc
  let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
    (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
  have hW (i j) : Continuous (fun t=>W t i j) :=
    (continuous_const.mul (hθc j.1)).mul (effective_physical_rim_ratio_continuous g u θ hθc i j)
  have hRc (t i j) : |effectiveNativeRimMatrix g u h θ t i j|≤(4:ℝ)/h :=
    (effective_native_rim_entry_absolute g u hh θ t (fun e=>hθ e t) i j).trans
      (div_le_div_of_nonneg_right (by norm_num) hh.le)
  let m := fun s=>Real.exp (-s)*θ (x ⟨p+1,by omega⟩).1 s
  have hm : Continuous m := (Real.continuous_exp.comp continuous_neg).mul (hθc (x ⟨p+1,by omega⟩).1)
  have hK : Continuous (fun z : ℝ×ℝ=>Real.exp z.1*Real.exp z.2*
      (m (max z.1 z.2)*(1-m (min z.1 z.2)))) :=
    ((Real.continuous_exp.comp continuous_fst).mul (Real.continuous_exp.comp continuous_snd)).mul
      ((hm.comp (continuous_fst.max continuous_snd)).mul
        (continuous_const.sub (hm.comp (continuous_fst.min continuous_snd))))
  let Rm := effectiveNativeRimMatrix g u h θ
  let L₀ := fun (i : Fin p) t=>W t (x ⟨i.1,by omega⟩) (x ⟨i.1+1,by omega⟩)
  let R₀ := fun (j : Fin q) t=>W t (x ⟨p+q+2-j.1,by omega⟩) (x ⟨p+q+1-j.1,by omega⟩)
  let l := fun t=>Rm t (x ⟨p,by omega⟩) (x ⟨p+1,by omega⟩)
  let r := fun t=>Rm t (x ⟨p+2,by omega⟩) (x ⟨p+1,by omega⟩)
  let K := fun z : ℝ×ℝ=>Real.exp z.1*Real.exp z.2*(m (max z.1 z.2)*(1-m (min z.1 z.2)))
  have hl : Continuous l := (continuous_apply _).comp ((continuous_apply _).comp hR)
  have hr : Continuous r := (continuous_apply _).comp ((continuous_apply _).comp hR)
  change |(-1:ℝ)^(p+q+2)*(∫ z in Icc 0 U ×ˢ Icc 0 V,
    effectiveArmOrderedConvolution L₀ z.1 U*l z.1*K z*r z.2*effectiveArmOrderedConvolution R₀ z.2 V)|≤_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine effective_short_spoke_word_absolute L₀ R₀ (fun i=>hW _ _) (fun j=>hW _ _)
    l r hl hr K hK hU hV (by positivity : 0≤(4:ℝ)/h) (by norm_num : 0≤(2:ℝ))
    (fun i t=>hE _ _ _) (fun i t=>hE _ _ _) (fun t=>hRc _ _ _) (fun t=>hRc _ _ _) ?_
  intro z hz
  have hMin : min z.1 z.2∈Icc 0 S := ⟨le_min hz.1.1 hz.2.1,
    (min_le_left _ _).trans (hz.1.2.trans hUS)⟩
  have hMax : max z.1 z.2∈Icc 0 S := ⟨hz.1.1.trans (le_max_left _ _),
    max_le (hz.1.2.trans hUS) (hz.2.2.trans hVS)⟩
  have hMinP := effective_native_survival_phase_model C τ M hM hh hMin (x ⟨p+1,by omega⟩).1
  have hMaxP := effective_native_survival_phase_model C τ M hM hh hMax (x ⟨p+1,by omega⟩).1
  exact effective_heterogeneous_spoke_log_envelope m hMaxP.1 hMinP.1 hMinP.2
    (by unfold m; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hθ _ _).2 (Real.exp_nonneg _))

#print axioms effective_native_short_closed_spoke_abs
end
end JSP960.TrueFourCycle

