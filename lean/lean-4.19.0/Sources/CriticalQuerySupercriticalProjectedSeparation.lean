module

public import CriticalQuerySupercriticalProjectedSupportAtom
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

theorem native_small_support_except_tv {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : FiniteLaw A) (S : Finset A) (bad : A→Prop) (β : ℝ) (hβ : 0≤β)
    (hP : eventProb P (fun y=>y∈S∨bad y)=1)
    (hAtom : ∀ y∈S,¬bad y→Q.mass y≤β) :
    1-eventProb Q bad-(S.card:ℝ)*β≤halfMassL1 P Q := by
  classical
  let W := univ.filter (fun y=>y∈S∨bad y)
  have hQ : eventProb Q (fun y=>y∈S∨bad y)≤eventProb Q bad+(S.card:ℝ)*β := by
    unfold eventProb
    have hc : (S.card:ℝ)*β=∑ y : A,if y∈S then β else 0 := by
      rw [←sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [hc,←sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases hb : bad y
    · by_cases hs : y∈S
      · have h := (le_add_of_nonneg_right hβ (a:=Q.mass y))
        simpa only [hs,hb,true_or,ite_true] using h
      · simp only [hs,hb,false_or,ite_true,ite_false,add_zero,le_rfl]
    · by_cases hs : y∈S
      · simpa only [hs,hb,or_false,ite_true,ite_false,zero_add] using hAtom y hs hb
      · simp only [hs,hb,or_false,ite_false,add_zero,le_rfl]
  have hSome (L : FiniteLaw A) : eventProb L (fun y=>y∈S∨bad y)=∑ y∈W,L.mass y := by
    unfold eventProb W
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : y∈S∨bad y <;> simp only [h,ite_true,ite_false]
  have hV := eventTV_of_halfMassL1 P Q W
  rw [←hSome,←hSome,hP] at hV
  have hh := (le_abs_self (1-eventProb Q (fun y=>y∈S∨bad y))).trans hV
  linarith only [hQ,hh]

set_option maxHeartbeats 3300000 in
theorem native_projected_degree_support_separation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V)
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hh : q≤1/2) (L m : ℕ)
    (select : Finset (Fin k×Fin k)→Finset (Fin k)) :
    let P := nativeHostHoleLabelledLaw G U k hk d
    let Q := nativeERResidualOrdinalLaw k q hq h1
    let f := nativePositionInducedReport k select
    let bad := fun y : Finset (Fin k)×Finset (Fin k×Fin k)=>m<y.1.card∨(nativeCanvasPositivePairs k y.2).card<L
    1-eventProb (mapLaw Q f) bad-(2^k*(Fintype.card V)^m:ℝ)*q^L/Real.exp (-2*((k:ℝ)*q)^3)≤halfMassL1 P Q := by
  dsimp only
  let P := nativeHostHoleLabelledLaw G U k hk d
  let Q := nativeERResidualOrdinalLaw k q hq h1
  let f := nativePositionInducedReport k select
  let bad := fun y : Finset (Fin k)×Finset (Fin k×Fin k)=>m<y.1.card∨(nativeCanvasPositivePairs k y.2).card<L
  let ζ := Real.exp (-2*((k:ℝ)*q)^3)
  let T := (univ : Finset (nativeFilteredSupportCodes V k m)).image (nativeFilteredSupportRead G d k m)
  let : Nonempty V := ⟨d⟩
  have hc : T.card≤2^k*(Fintype.card V)^m :=
    card_image_le.trans (card_univ.trans_le (native_filtered_support_code_card k m))
  have hTrue : eventProb (mapLaw P f) (fun y=>y∈T∨bad y)=1 := by
    let : Fintype (Fin k↪↥U) := Fintype.ofFinite _
    let : Nonempty (Fin k↪↥U) := physical_rank_injection_nonempty U k hk
    unfold P
    rw [native_labelled_hole_is_uniform_injection,map_comp_law,native_eventProb_mapLaw_pullback]
    have he : (fun y=>y∈T∨bad y) ∘ (f ∘ nativeInjectionPairs G U k) =
        (fun _ : Fin k↪↥U=>True) := by
      funext e
      apply propext
      refine ⟨fun _=>trivial,fun _=>?_⟩
      by_cases h : (select (nativeInjectionPairs G U k e)).card≤m
      · obtain ⟨c,hc⟩ := native_filtered_support_read_injection G U d k m select e h
        exact Or.inl (mem_image.mpr ⟨c,mem_univ _,hc⟩)
      · exact Or.inr (Or.inl (lt_of_not_ge h))
    rw [he,eventProb_true]
  have hZ := native_reference_triangle_veto_positive_bound k q hq.le h1 hh
  have hAtoms (y : Finset (Fin k)×Finset (Fin k×Fin k)) (_h : y∈T) (hy : ¬bad y) :
      (mapLaw Q f).mass y≤q^L/ζ := native_projected_tf_positive_atom k L q hq h1 ζ
        (Real.exp_pos _) hZ select y (Nat.le_of_not_gt (fun hh=>hy (Or.inr hh)))
  have hSmall := native_small_support_except_tv (mapLaw P f) (mapLaw Q f) T bad _
    (by positivity : 0≤q^L/ζ) hTrue hAtoms
  have hc' : (T.card:ℝ)≤2^k*(Fintype.card V)^m := by exact_mod_cast hc
  have hMul := mul_le_mul_of_nonneg_right hc' (by positivity : 0≤q^L/ζ)
  have hContra := halfMassL1_mapLaw_contraction P Q f
  -- Pushforward can only reduce the distance.
  change 1-eventProb (mapLaw Q f) bad- (2^k*(Fintype.card V)^m:ℝ)*q^L/ζ≤halfMassL1 P Q
  rw [mul_div_assoc]
  linarith only [hSmall,hMul,hContra]

#print axioms native_projected_degree_support_separation
end
end JSP960.CriticalQuery.FixedSample

