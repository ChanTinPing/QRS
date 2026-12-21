module

public import BookPrivateCavitySameMStaticPositiveT4NativePatternL2
public import TerminalDegreeLateEnergyPortableT4NativeLower
public import TerminalDegreeLateEnergyPortableT4NativeUpper
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Finset Filter Reservoir JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology Classical
noncomputable section


set_option maxHeartbeats 2200000
theorem actual_static_path_L2_finite_cap_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (L : ℕ) (hL : 0<L)  :
    Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i))
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 L):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-t4FreeB^(2*L+1))^2)) atTop (𝓝 0) := by
  classical
  have hL0 : 0<L := hL
  let U := PositivePathVertex L
  letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
  let a : PositivePathVertex L := .inl false
  
  let E := orientedPositivePathEdges a
  let A (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := G.1
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let n (i : ℕ) : ℝ := Fintype.card (W i⊕Bool)
  let C : ℝ := Fintype.card (@ExactPositiveOverlapChart U U)
  let b := t4FreeB
  let X (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) : ℝ :=
    Fintype.card (staticLabelledAlternatingPath G.1 L)
  have hCard : E.card=(2*L+1) := by
    exact orientedPositivePathEdges_card a
  have hn : Tendsto n atTop atTop := by
    change Tendsto (fun i=>(Fintype.card (W i⊕Bool):ℝ)) atTop atTop
    simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.comp hInf).atTop_add tendsto_const_nhds
  have hb : 0≤b := by unfold b t4FreeB; positivity
  have hble : b≤1 := (sq_le_sq₀ hb (by norm_num)).mp (by rw [show b=t4FreeB from rfl,t4_freeB_square]; norm_num)
  have hbpow : (b^(2*L+1))^2≤1 := pow_le_one₀ (by positivity) (pow_le_one₀ hb hble)
  have hTerm := ((hn.const_div_atTop (2*((L:ℝ)+3)^2)).add
    (((tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).comp hn).const_mul (C*2)))
  simp only [mul_zero,add_zero,neg_div] at hTerm
  have hMain : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(X i G/(n i)^(5/2:ℝ)-b^(2*L+1))^2)) atTop (𝓝 0) := by
    apply t4_nonnegative_eventual_budget_zero
      (fun i=>sum_nonneg (fun G _=>mul_nonneg (actualPhysicalStaticMass_nonneg _ G) (sq_nonneg _))) hTerm
    intro η hη
    have hLower := t4_actual_carrier_pattern_lower_portable E (positivePathRank a)
      (fun x hx=>(orientedPositivePathEdges_member a x hx).2)
      positivePathTemplateAdj positivePathAdj_sym
      (fun x hx=>(orientedPositivePathEdges_member a x hx).1)
      t4_path_triangle_free hInf (by rw [hCard]; omega) η hη.1
    filter_upwards [hLower,t4_actual_carrier_pattern_upper_portable hInf (2*L+1) η hη.1,
      hInf.eventually_ge_atTop (L+3)] with i hLw hUp hN
    have hN' : L+3≤Fintype.card (W i⊕Bool) := by
      rw [Fintype.card_sum,Fintype.card_bool]
      omega
    have hS : ∀ G x y,A i G x y=A i G y x := fun G=>G.2.1
    have hOne (f : PositivePathVertex L↪(W i⊕Bool)) :
        (1-η)*(b^(2*L+1)*(n i)^(-((2*L+1):ℕ)/2:ℝ))≤
        weightedTest (P i) (fun G=>positivePathEmbeddingBool (A i G) L f) := by
      have hh := hLw f
      rw [hCard] at hh
      simp only [positivePath_query_iff_actual_edge_test (A i _) (hS _) f a]
      exact hh
    have hTwo := positivePath_disjoint_upper_by_terminal_templates (A i) hS (P i)  b η hUp
    have hUp' : ∀ H : Finset ((W i⊕Bool)×(W i⊕Bool)),H.card≤(2*L+1)*2 →
        (∃ rank : (W i⊕Bool)→ℕ,∀ e∈H,rank e.1<rank e.2) →
        (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
        weightedTest (P i) (fun x=>positiveHostHit (A i x) H)≤2*(1/Real.sqrt (n i))^H.card := by
      intro H hH hr hd
      exact boundedPositiveTerminalUpper_coarse (A i) (P i) (2*L+1) b η hb hble hη.1.le hη.2.le
        (by omega) hUp H (by omega) hr hd
    have hM := actualPositivePath_moment_from_relatives (A i) hS (P i)
      (actualPhysicalStaticMass_nonneg _) (actualPhysicalStaticMass_total _)
      L hL0 hN' b η 2 hb hη.1.le hη.2.le (by norm_num) hOne hTwo hUp'
    dsimp only at hM
    refine hM.trans ?_
    change (b^(2*L+1))^2*(3*η+2*((L:ℝ)+3)^2/n i)+C*2*(n i)^(-1/2:ℝ)≤_
    have hf : 0≤3*η+2*((L:ℝ)+3)^2/n i := by have hη0 := hη.1; unfold n; positivity
    have hB := mul_le_mul_of_nonneg_right hbpow hf
    simp only [Function.comp_apply,neg_div]
    linarith only [hB]
  have hn' : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hInf
  apply finiteWeightedMean_to_outside_fifth_scale P (fun i=>actualPhysicalStaticMass_nonneg _)
    (fun i=>actualPhysicalStaticMass_total _) X (fun i=>(Fintype.card (W i):ℝ)) hn' (b^(2*L+1))
  simpa only [n,Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat] using hMain


set_option maxHeartbeats 1000000 in
theorem actual_static_chord_L2_finite_cap_portable
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (L : ℕ) (hL : 2≤L)  :
    Tendsto (fun i=>finiteWeightedMean (actualPhysicalStaticMass (W i))
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 L):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-t4FreeB^(2*L+3))^2)) atTop (𝓝 0) := by
  classical
  have hL0 : 0<L := by omega
  let U := PositiveChordVertex L
  letI : Fintype (@ExactPositiveOverlapChart U U) := Fintype.ofFinite _
  let a : PositivePathVertex L := .inl false
  let a' : PositiveChordVertex L := .inl a
  let E := orientedPositiveChordEdges a'
  let A (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := G.1
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let n (i : ℕ) : ℝ := Fintype.card (W i⊕Bool)
  let C : ℝ := Fintype.card (@ExactPositiveOverlapChart U U)
  let b := t4FreeB
  let X (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) : ℝ :=
    Fintype.card (staticLabelledAlternatingFreshChord G.1 L)
  have hCard : E.card=(2*L+3) := by
    rw [show E=orientedPositiveChordEdges a' from rfl,orientedPositiveChordEdges_card hL0]
    change 2*L+1+2=_
    omega
  have hn : Tendsto n atTop atTop := by
    change Tendsto (fun i=>(Fintype.card (W i⊕Bool):ℝ)) atTop atTop
    simp only [Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.comp hInf).atTop_add tendsto_const_nhds
  have hb : 0≤b := by unfold b t4FreeB; positivity
  have hble : b≤1 := (sq_le_sq₀ hb (by norm_num)).mp (by rw [show b=t4FreeB from rfl,t4_freeB_square]; norm_num)
  have hbpow : (b^(2*L+3))^2≤1 := pow_le_one₀ (by positivity) (pow_le_one₀ hb hble)
  have hTerm := ((hn.const_div_atTop (2*((L:ℝ)+4)^2)).add
    (((tendsto_rpow_neg_atTop (by norm_num : 0<(1/2:ℝ))).comp hn).const_mul (C*2)))
  simp only [mul_zero,add_zero,neg_div] at hTerm
  have hMain : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(X i G/(n i)^(5/2:ℝ)-b^(2*L+3))^2)) atTop (𝓝 0) := by
    apply t4_nonnegative_eventual_budget_zero
      (fun i=>sum_nonneg (fun G _=>mul_nonneg (actualPhysicalStaticMass_nonneg _ G) (sq_nonneg _))) hTerm
    intro η hη
    have hLower := t4_actual_carrier_pattern_lower_portable E (positiveChordRank a')
      (fun x hx=>(orientedPositiveChordEdges_member a' x hx).2)
      (positiveChordTemplateAdj true) (positiveChordAdj_sym true)
      (fun x hx=>(orientedPositiveChordEdges_member a' x hx).1)
      (t4_chord_triangle_free hL true) hInf (by rw [hCard]; omega) η hη.1
    filter_upwards [hLower,t4_actual_carrier_pattern_upper_portable hInf (2*L+3) η hη.1,
      hInf.eventually_ge_atTop (L+4)] with i hLw hUp hN
    have hN' : L+4≤Fintype.card (W i⊕Bool) := by
      rw [Fintype.card_sum,Fintype.card_bool]
      omega
    have hS : ∀ G x y,A i G x y=A i G y x := fun G=>G.2.1
    have hOne (f : PositiveChordVertex L↪(W i⊕Bool)) :
        (1-η)*(b^(2*L+3)*(n i)^(-((2*L+3):ℕ)/2:ℝ))≤
        weightedTest (P i) (fun G=>positiveChordEmbeddingBool (A i G) L f) := by
      have hh := hLw f
      rw [hCard] at hh
      simp only [positiveChord_query_iff_actual_edge_test (A i _) (hS _) f a]
      exact hh
    have hTwo := positiveChord_disjoint_upper_by_terminal_templates (A i) hS (P i) hL0  b η hUp
    have hUp' : ∀ H : Finset ((W i⊕Bool)×(W i⊕Bool)),H.card≤(2*L+3)*2 →
        (∃ rank : (W i⊕Bool)→ℕ,∀ e∈H,rank e.1<rank e.2) →
        (∀ v,(H.filter (fun e=>e.2=v)).card≤2) →
        weightedTest (P i) (fun x=>positiveHostHit (A i x) H)≤2*(1/Real.sqrt (n i))^H.card := by
      intro H hH hr hd
      exact boundedPositiveTerminalUpper_coarse (A i) (P i) (2*L+3) b η hb hble hη.1.le hη.2.le
        (by omega) hUp H (by omega) hr hd
    have hM := actualPositiveChord_moment_from_relatives (A i) hS (P i)
      (actualPhysicalStaticMass_nonneg _) (actualPhysicalStaticMass_total _)
      L hL0 hN' b η 2 hb hη.1.le hη.2.le (by norm_num) hOne hTwo hUp'
    dsimp only at hM
    refine hM.trans ?_
    change (b^(2*L+3))^2*(3*η+2*((L:ℝ)+4)^2/n i)+C*2*(n i)^(-1/2:ℝ)≤_
    have hf : 0≤3*η+2*((L:ℝ)+4)^2/n i := by have hη0 := hη.1; unfold n; positivity
    have hB := mul_le_mul_of_nonneg_right hbpow hf
    simp only [Function.comp_apply,neg_div]
    linarith only [hB]
  have hn' : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hInf
  apply finiteWeightedMean_to_outside_fifth_scale P (fun i=>actualPhysicalStaticMass_nonneg _)
    (fun i=>actualPhysicalStaticMass_total _) X (fun i=>(Fintype.card (W i):ℝ)) hn' (b^(2*L+3))
  simpa only [n,Fintype.card_sum,Fintype.card_bool,Nat.cast_add,Nat.cast_ofNat] using hMain
end
end JSP960.BookPrivateCavity.SameM
