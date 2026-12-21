module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingLiveRows
public import BookPrivateCavitySameMStaticTrueDegreeGateHostVertexInventory
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualLimitBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_inventory_card_eq_degree (G : Graph) (hG : G.Nodup) (v : ℕ) :
    (degreeGateVertexInventory G.toFinset v).card=degree G v := by
  rw [degree,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (hG.filter _)]
  congr 1
  ext e
  simp only [degreeGateVertexInventory,List.mem_toFinset,List.mem_filter,mem_filter,incident,
    Bool.or_eq_true,decide_eq_true_eq]
  tauto

theorem degree_gate_true_prefix_scale {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ G,
    degreeGateStrongPrefix N r a i G→
    let p := degreeAuxMass N i/degreeAuxMass N 0
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    0<p ∧ 0<h ∧ ((N:ℝ)^2*p*h/18)≤((liveProposals (physicalCompleteOffers N) G).card:ℝ) ∧
    ∀ v : Fin N,((degreeGateVertexInventory G.toFinset v.val).card:ℝ)≤3*(N:ℝ)*p := by
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hSmall : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-a)≤1/2 :=
    ((tendsto_rpow_neg_atTop ha).comp hCast).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)) |>.mono (fun _ h=>h.le)
  filter_upwards [hSmall,eventually_ge_atTop (12:ℕ)] with N hSmall hN
  intro r i G hg p h
  obtain ⟨hG,hMass,_,Y,hY,hRows⟩ := t4_actual_good_rows N hN a i G hg.1
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hW := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
  have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hW.2.2.1
  have hM₀eq : degreeAuxMass N 0=lowerCommonM₀ N := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    simp [degreeAuxMass]
  have hM₀ : (N:ℝ)^2/3≤degreeAuxMass N 0 := by
    have H := Nat.cast_choose_two ℝ N
    dsimp [degreeAuxMass]
    nlinarith [mul_nonneg hN0.le (sub_nonneg.mpr hN3)]
  have hM₀pos : 0<degreeAuxMass N 0 := (by positivity : 0<(N:ℝ)^2/3).trans_le hM₀
  have hMpos : 0<degreeAuxMass N i := by
    have hw0 := (div_pos (Real.rpow_pos_of_pos hN0 (3/2+sharedCutEta)) (by norm_num : (0:ℝ)<4)).trans_le hW.1
    simpa [degreeAuxMass,wheelCutMass,wheel_completeMass_choose] using hw0
  have hp : 0<p := div_pos hMpos hM₀pos
  have hpEq : sharedBFLp N i=p := by unfold p sharedBFLp bflNoiseDensity degreeAuxMass; simp
  have hM : ((G.toFinset.card:ℝ))=degreeAuxMass N 0*p := by
    calc
      _ = degreeAuxMass N i := by rw [hMass,←hM₀eq]; simp [degreeAuxMass]
      _ = _ := by dsimp [p]; field_simp
  have hL (e : Edge) (he : e∈G) : h/2≤((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) := by
    have hd := hg.1.1.1.2.2 e (List.mem_toFinset.mpr he)
    rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking] at hd
    change |((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)-h|≤(N:ℝ)^(-a)*h at hd
    have hA := mul_le_mul_of_nonneg_right hSmall hh.le
    linarith only [(abs_le.mp hd).1,hA]
  have hCount : ((G.toFinset.card:ℝ))*(h/2)≤3*((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
    rw [←liveProposals_card_via_codegrees]
    calc
      _=∑ _∈G.toFinset,h/2 := by rw [sum_const,nsmul_eq_mul]
      _≤_ := sum_le_sum fun e he=>hL e (List.mem_toFinset.mp he)
  have hLow : (N:ℝ)^2*p*h/18 ≤ ((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
    rw [hM] at hCount
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₀ hp.le) (div_nonneg hh.le (by norm_num : (0:ℝ)≤2))
    nlinarith only [h,hCount]
  refine ⟨hp,hh,hLow,?_⟩
  intro v
  rw [degree_gate_inventory_card_eq_degree G hG]
  have hdg := hg.1.1.2.2
  have hV : v.val∈range N := mem_range.mpr v.isLt
  have hD : |(degree G v.val:ℝ)-(N:ℝ)*sharedBFLp N i| <
      (2*(N:ℝ)^(-canonicalBFLError))*((N:ℝ)*sharedBFLp N i) := lt_of_not_ge (fun h=>hdg ⟨v.val,hV,hi,h⟩)
  have hx : (N:ℝ)^(-canonicalBFLError)≤1 := by
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
  rw [hpEq] at hD
  have htt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤2))
    (mul_nonneg hN0.le hp.le)
  nlinarith only [(lt_of_le_of_lt (le_abs_self _) hD),htt]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
