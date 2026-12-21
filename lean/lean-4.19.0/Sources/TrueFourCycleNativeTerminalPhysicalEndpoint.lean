module

public import TrueFourCycleNativeTerminalGeometry
public import BookPrivateCavityBFLStripeTransfer
public import RemovalTerminalLawEarlyTrackingBFLRoleUniformPrefix
@[expose] public section

/-! Physical endpoint certification on the canonical BFL stripe and
degree events. The cut, actual graph, and all-pair wedge counts are
the same as in the maximum-codegree proof. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Filter
open scoped BigOperators Topology
noncomputable section

def nativeC4CutA : ℝ := canonicalBFLError

theorem native_c4_cut_a_pos : 0<nativeC4CutA := by
  norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]

theorem native_c4_cut_a_thin : nativeC4CutA≤2*sharedCutEta := by
  norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM,sharedCutEta]

theorem eventually_canonical_native_C4_handoff :
    ∀ᶠ n : ℕ in atTop,∀ G : Graph,
      let H := lowerCommonSteps n
      let z : TrackingState := ⟨G,H,fun _ => 0,fun _ => 0⟩
      sharedBFLBeforeStrips n canonicalBFLM canonicalBFLGamma H G →
      ¬sharedBFLDegreeBad n canonicalBFLError z →
      wheelGuard n H (2^(33+1)-3) (lowerCommonM₀ n) ((n:ℝ)^(-nativeC4CutA/4)) H G →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G ∧
        NativeTerminalC4Geometry n G := by
  let C := bflSignedWeight canonicalBFLM 1 0
  have hΓ : nativeC4CutA<canonicalBFLGamma := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hM : 3≤canonicalBFLM := by norm_num [canonicalBFLM]
  have hMcut : 1/(canonicalBFLM:ℝ)≤1/10000000000 := by norm_num [canonicalBFLM]
  have hLive := eventually_sharedBFL_liveRow_defect canonicalBFLM hM hMcut canonicalBFLGamma
  have hAbs := eventual_const_rpow_absorption (c:=C) (a:=(-canonicalBFLGamma)) (b:=(-nativeC4CutA))
    (by linarith only [hΓ])
  have hDP := eventual_const_rpow_absorption (c:=6) (a:=1/2+sharedCutEta) (b:=(101/200:ℝ))
    (by norm_num [sharedCutEta])
  have hQP := eventual_const_rpow_absorption (c:=4*(1+C)) (a:=2*sharedCutEta) (b:=(1/200:ℝ))
    (by norm_num [sharedCutEta])
  filter_upwards [hLive,hAbs,hDP,hQP,eventually_ge_atTop (12:ℕ)]
    with n hLiveN hAbsN hDP hQP hn
  intro G H z hStrip hDegree hWheel
  have hH : z.index=sharedBFLH n := rfl
  have hS : physicalCompleteStateOK n z ∧ sharedBFLStripe n canonicalBFLM canonicalBFLGamma z :=
    ((sharedBFLBeforeStrips_iff n canonicalBFLM canonicalBFLGamma z).mp hStrip).2
  have hOK : CompleteAcceptedAt n H G := hS.1
  obtain ⟨hNodup,hMass,hLab⟩ := complete_accepted_geometry hOK
  have hCanon : Canonical G := fun e he => (hLab e he).1
  have hBound : ∀ e∈G.toFinset,e.2<n := fun e he => (hLab e (List.mem_toFinset.mp he)).2
  have labelCover := completeTriangleRoster_covers n G hBound
  let N := (n:ℝ)
  let D := lowerCommonD n
  let p := lowerCommonP n
  have hN1 : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have hD0 : 0≤D := by unfold D lowerCommonD actualCodegreeTarget; positivity
  have hC0 : 0≤C := by unfold C bflSignedWeight; positivity
  have hEq : D=wheelCutDensity n (lowerCommonM₀ n) H := by
    rw [lowerCommonM₀_matches_completeMass]
    exact lowerCommonD_matches_wheelDensity n
  have hLive' (e : Edge) (he : e∈G.toFinset) :
      |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-D|≤N^(-nativeC4CutA)*D := by
    rw [hEq]
    exact (hLiveN z hS.1 le_rfl hS.2 e he).trans
      (mul_le_mul_of_nonneg_right hAbsN (hEq ▸ hD0))
  refine ⟨⟨hNodup,hCanon,hBound,hMass,labelCover,hLive',hWheel⟩,?_⟩
  have hη := sharedCutEta_lower_admissible.1.le
  have hη' : sharedCutEta≤(1:ℝ)/2 := by norm_num [sharedCutEta]
  obtain ⟨hp0,hp,_,hD⟩ := integer_cut_polynomial_corridor hη hη' hn
  have hpPos : 0<p := (Real.rpow_pos_of_pos hN0 _).trans_le hp0
  have hD' : D≤4*N^(2*sharedCutEta) := by
    change D≤4*(N^sharedCutEta)^2 at hD
    rw [←Real.rpow_mul_natCast hN0.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring] at hD
    exact hD
  have hNP : N*p≤2*N^(1/2+sharedCutEta) := by
    have h := mul_le_mul_of_nonneg_left hp hN0.le
    change N*p≤N*(2*N^sharedCutEta/N^(1/2:ℝ)) at h
    apply h.trans_eq
    calc
      _ = 2*(N*N^sharedCutEta)/N^(1/2:ℝ) := by ring
      _ = _ := by
        conv_lhs => lhs; rhs; lhs; rw [←Real.rpow_one N]
        rw [←Real.rpow_add hN0,mul_div_assoc,←Real.rpow_sub hN0]
        congr 2
        ring
  apply native_c4_geometry_of_physical_counts n G hNodup hCanon (fun e he => (hLab e he).2)
  · intro a
    have hF : |(degree G a.val:ℝ)-N*p|≤(2*N^(-canonicalBFLError))*(N*p) := by
      apply le_of_lt
      apply lt_of_not_ge
      intro h
      exact hDegree ⟨a.val,Finset.mem_range.mpr a.isLt,le_of_eq hH,h⟩
    have hR : N^(-canonicalBFLError)≤1 := by
      rw [←Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by
        norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    have hW := mul_le_mul_of_nonneg_right hR (mul_nonneg hN0.le hpPos.le)
    have hSee : (degree G a.val:ℝ)≤3*(N*p) := by linarith only [hW,(abs_le.mp hF).2]
    exact hSee.trans ((mul_le_mul_of_nonneg_left hNP (by norm_num)).trans_eq (by ring) |>.trans hDP)
  · intro a b hab
    have hPos : 0<sharedBFLζ n canonicalBFLM canonicalBFLGamma H :=
      (sharedBFL_zeta_bound hn (le_of_eq hH) hMcut).1
    have hPair := bflRole_actual_pairs_before_exit hM (sharedBFLp n)
      (sharedBFLζ n canonicalBFLM canonicalBFLGamma) z a b hab
      (physicalCompleteOffers n) (fun _ => mem_physicalCompleteOffers)
      (fun e he => hCanon e he) hpPos hPos hStrip.2.2
    have hZ : sharedBFLζ n canonicalBFLM canonicalBFLGamma H≤1 := by
      apply (sharedBFL_zeta_bound hn (le_of_eq hH) hMcut).2.trans
      rw [←Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN1
        (by norm_num [canonicalBFLGamma,canonicalBFLM])
    change |((allPairWedges (physicalCompleteOffers n) G (edge a.val b.val)).card:ℝ)-D|≤
      C*sharedBFLζ n canonicalBFLM canonicalBFLGamma H*D at hPair
    have hEv := (abs_le.mp hPair).2
    have hCZ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hC0) hD0
    have hUP : ((allPairWedges (physicalCompleteOffers n) G (edge a.val b.val)).card:ℝ)≤(1+C)*D := by
      nlinarith only [hCZ,hEv]
    have hEq' : (1+C)*(4*N^(2*sharedCutEta))=4*(1+C)*N^(2*sharedCutEta) := by ac_rfl
    exact hUP.trans ((mul_le_mul_of_nonneg_left hD' (add_nonneg zero_le_one hC0)).trans
      (hEq'.le.trans hQP))

end
end JSP960.TrueFourCycle

