module

public import TrueFourCycleEffectiveMixedNativeFace
public import TrueFourCycleEffectiveMixedNativeDuplicate
public import TrueFourCycleEffectiveShortOccupiedPathChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory Matrix
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

theorem effective_actual_prefix_vertex_card {N r i : ℕ} {a : ℝ} {g : Graph}
    (hg : degreeGateStrongPrefix N r a i g) : Fintype.card (GraphVertex g)≤N := by
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hSort (f : Edge) (hf : f∈g.toFinset) : f.1<f.2 := (hGeo f (List.mem_toFinset.mp hf)).1
  have hB (f : Edge) (hf : f∈g.toFinset) : f.2<N := (hGeo f (List.mem_toFinset.mp hf)).2
  let F : GraphVertex g → Fin N := fun u=>⟨u.1,effective_physical_graph_vertex_bound N g u hSort hB⟩
  have hF : Function.Injective F := fun _ _ hu=>Subtype.ext (congrArg Fin.val hu)
  exact (Fintype.card_le_of_injective F hF).trans_eq (Fintype.card_fin N)

theorem effective_actual_prefix_sum_anchors {N r i : ℕ} {a : ℝ} {g : Graph}
    (hg : degreeGateStrongPrefix N r a i g) (f : GraphVertex g→ℝ) {c : ℝ}
    (hc : 0≤c) (hf : ∀ u,f u≤c) : (∑ u,f u)≤(N:ℝ)*c := by
  calc
    _ ≤ ∑ _ : GraphVertex g,c := Finset.sum_le_sum (fun u _=>hf u)
    _ = (Fintype.card (GraphVertex g):ℝ)*c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast effective_actual_prefix_vertex_card hg) hc

/-- Pull back the native ordered arms to a single field using the uniqueness of
the actual cavity phase profile. The two cutoff heights need not be equal. -/
def effectiveNativeMixedSpokeScore {I : Type*} [Fintype I] [DecidableEq I]
    (F : ℝ→EffectiveEucEnd I) (M : Matrix I I ℝ) (H : ℝ×ℝ→Matrix I I ℝ)
    (k : ℕ) (U V : ℝ) : ℝ :=
  effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict (Icc 0 U ×ˢ Icc 0 V)) (fun z=>
    effectiveArmTotal F false z.1 U*H z*(effectiveArmTotal F false z.2 V)ᵀ -
      effectiveArmHead F false (k+1) z.1 U*H z*(effectiveArmHead F false (k+1) z.2 V)ᵀ))

def effectiveNativeMixedFaceScore {I : Type*} [Fintype I] [DecidableEq I]
    (F : ℝ→EffectiveEucEnd I) (M : Matrix I I ℝ) (H : ℝ→Matrix I I ℝ)
    (k : ℕ) (U V : ℝ) : ℝ :=
  effectiveOccupiedAbs M (effectiveEntryIntegral (volume.restrict (Icc 0 (min U V))) (fun z=>
    effectiveArmTotal F false z U*H z*(effectiveArmTotal F false z V)ᵀ -
      effectiveArmHead F false (k+1) z U*H z*(effectiveArmHead F false (k+1) z V)ᵀ))

def effectiveMixedLengthEnvelope (k : ℕ) (U V : ℝ) : ℝ :=
  (1+((k+1:ℕ):ℝ)*10^(k+1:ℕ))*
    (U^(k+1)/((k+1).factorial:ℝ)+V^(k+1)/((k+1).factorial:ℝ))

set_option maxHeartbeats 2200000 in
theorem effective_native_mixed_spoke_face_joint {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ k l : ℕ, ∀ᶠ N : ℕ in atTop, ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r a i g →
      let h := sharedBFLD N i
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ b∈T,Eligible g b := fun _ hb=>(mem_filter.mp hb).2
      let C := physicalCatalog g T hw
      ∃ (τ : CutFace T) (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
        Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M) ∧
        ∀ U V, 0≤U → 0≤V → U≤degreeGateNormHorizon h → V≤degreeGateNormHorizon h →
        let θ := fun e=>effectiveCavityPhaseRatio C τ M h (degreeGateNormHorizon h) e
        (∑ u : GraphVertex g,
          let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u h)
            (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
          let F := fun t=> -(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (W t))
          let B := fun x y=>h*effectivePhysicalLink g u h x y
          let R := effectiveNativeRimMatrix g u h θ
          let H₀ := effectiveNormalizedSpokeCentre R
            (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s)
          let H₁ := fun s=>Real.exp s • R s
          effectiveNativeMixedSpokeScore F B H₀ k U V + effectiveNativeMixedFaceScore F B H₁ l U V)≤
          (N:ℝ)*(512*h*effectiveMixedLengthEnvelope k U V+16*h*effectiveMixedLengthEnvelope l U V)*Real.exp (U+V) := by
  obtain ⟨k,hk⟩ := effective_native_mixed_positive_spoke_long ha haε hv hvε
  obtain ⟨l,hl⟩ := effective_native_mixed_positive_face_long ha haε hv hvε
  refine ⟨k,l,?_⟩
  filter_upwards [hk,hl,eventually_ge_atTop (12:ℕ)] with N hkN hlN hN
  intro r i g hg h T hw C
  obtain ⟨τ,M,hM,hS⟩ := hkN r i g hg
  obtain ⟨σ,L,hL,hF⟩ := hlN r i g hg
  refine ⟨τ,M,hM,?_⟩
  intro U V hU hV hUS hVS θ
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hg.1.1.1.1).1
  have hEq : (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e)=θ := by
    funext e t
    exact effective_cavity_phase_profile_unique C σ τ L M hL hM hh e t
  let b := (512*h*effectiveMixedLengthEnvelope k U V+16*h*effectiveMixedLengthEnvelope l U V)*Real.exp (U+V)
  have hb : 0≤b := by unfold b effectiveMixedLengthEnvelope; positivity
  refine (effective_actual_prefix_sum_anchors hg _ hb ?_).trans_eq (by unfold b; ring)
  intro u
  have h₀ := hS u U V hU hV hUS hVS
  have h₁ := hF u U V hU hV hUS hVS
  change effectiveNativeMixedFaceScore
    (fun t=>-(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (effectiveWeightedLink
      (effectivePhysicalLink g u h)
      (effectivePhysicalArrivalRatio g u (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e) t)
      (effectivePhysicalRimRatio g u (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e) t))))
    (fun x y=>h*effectivePhysicalLink g u h x y)
    (fun s=>Real.exp s • effectiveNativeRimMatrix g u h
      (fun e=>effectiveCavityPhaseRatio C σ L h (degreeGateNormHorizon h) e) s) l U V≤_ at h₁
  rw [hEq] at h₁
  let R := (effectiveNativeRimMatrix g u h θ)
  let F := fun t=>-(effectiveMatrixCLM (I:=effectivePhysicalSpoke g u) (effectiveWeightedLink
      (effectivePhysicalLink g u h) (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)))
  let B := fun x y=>h*effectivePhysicalLink g u h x y
  unfold b effectiveMixedLengthEnvelope
  change effectiveNativeMixedSpokeScore F B (effectiveNormalizedSpokeCentre R _) k U V +
    effectiveNativeMixedFaceScore F B (fun s=>Real.exp s • R s) l U V ≤ _
  have hs₀ : effectiveNativeMixedSpokeScore F B (effectiveNormalizedSpokeCentre R
      (fun x : effectivePhysicalSpoke g u=>fun s=>Real.exp (-s)*θ x.1 s)) k U V ≤ _ := h₀
  refine (add_le_add hs₀ h₁).trans_eq ?_
  ring

#print axioms effective_native_mixed_spoke_face_joint
end
end JSP960.TrueFourCycle

