module

public import CriticalQueryTrueResidualForestNativeSixMoment
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

theorem forest_t4_nominal_pos (n : ℕ) (h : 0<n) : 0<t4Nominal n := by
  unfold t4Nominal
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<2*n by omega)))

theorem forest_t4_nominal_le_half (n : ℕ) (h : 0<n) :
    t4Nominal n≤(n:ℝ)^(-1/2:ℝ) := by
  unfold t4Nominal
  have hn : 0<(n:ℝ) := by exact_mod_cast h
  have hr : (n:ℝ)^(-1/2:ℝ)=(Real.sqrt (n:ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hn.le]
  rw [hr]
  exact inv_anti₀ (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt (by linarith))

set_option maxHeartbeats 500000 in
theorem forest_native_main_cycle_mean (τ : ℝ) (hτ : 0<τ) :
    ∀ᶠ n : ℕ in atTop,
      (n.descFactorial 6:ℝ)*(t4Nominal n)^6*(1-τ)≤forestNativeTemplateMean n id ∧
      forestNativeTemplateMean n id≤(n.descFactorial 6:ℝ)*(t4Nominal n)^6*(1+τ) := by
  classical
  have hT4 := t4_uniform_fixed_template_positive 6 6 (by decide)
    (by norm_num [sharedCutEta]) τ hτ
  filter_upwards [hT4,eventually_ge_atTop (1:ℕ)] with n hn hn1
  let q := t4Nominal n
  have hq : 0<q := forest_t4_nominal_pos n (by omega)
  have hLoop : ∀ i : Fin 6,id i≠id (i+1) := by decide
  have hQ (f : ForestSixBoundedEmbed n id) :
      q^6*(1-τ)≤t4OriginalPositive n (forestSixSupport f) ∧
      t4OriginalPositive n (forestSixSupport f)≤q^6*(1+τ) := by
    let f' := forestSixEmbedLabels f
    have hinj : Function.Injective f' := fun a b h=>congrArg Subtype.val (f.injective (Fin.ext h))
    have h := hn (forestC6Support f') (forest_C6_support_card f' hinj)
      (forest_C6_support_complete n f' hinj (fun i=>(f (sixPatternAt id i)).isLt))
      (forest_C6_support_no_triangle f' hinj) f' (forest_C6_support_endpoints f')
    change |t4OriginalPositive n (forestSixSupport f)/q^6-1|<τ at h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    constructor
    · rw [mul_comm]
      exact ((le_div_iff₀ (pow_pos hq 6)).mp (by linarith only [hl]))
    · rw [mul_comm]
      exact ((div_le_iff₀ (pow_pos hq 6)).mp (by linarith only [hu]))
  have hc : Fintype.card (ForestSixBoundedEmbed n id)=n.descFactorial 6 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
    simp [sixPatternVertices]
  rw [forest_native_template_mean_sum n id hLoop]
  constructor
  · have hh := sum_le_sum (s:=(univ:Finset (ForestSixBoundedEmbed n id))) (fun f _=>(hQ f).1)
    rwa [sum_const,nsmul_eq_mul,card_univ,hc,←mul_assoc] at hh
  · have hh := sum_le_sum (s:=(univ:Finset (ForestSixBoundedEmbed n id))) (fun f _=>(hQ f).2)
    rwa [sum_const,nsmul_eq_mul,card_univ,hc,←mul_assoc] at hh

set_option maxHeartbeats 500000 in
theorem forest_native_repeat_template_mean (c : Fin 6→Fin 6)
    (hLoop : ∀ i,c i≠c (i+1))
    (hRank : 2*(sixPatternVertices c).card≤(sixPatternEdges c).card+5) :
    ∀ᶠ n : ℕ in atTop,forestNativeTemplateMean n c≤2*(n:ℝ)^(5/2:ℝ) := by
  classical
  let e := (sixPatternEdges c).card
  let v := (sixPatternVertices c).card
  have he : e≤6 := six_pattern_edges_le_six c
  have he' : (e:ℝ)≤6 := by exact_mod_cast he
  by_cases he2 : 2≤e
  · have hRange : ((e:ℝ)+55)*sharedCutEta<1/2 := by
      norm_num [sharedCutEta]
      linarith only [he']
    have hT4 := t4_uniform_fixed_template_positive e 6 he2 hRange 1 (by norm_num)
    filter_upwards [hT4,eventually_ge_atTop (1:ℕ)] with n hn hn1
    have hn1' : 1≤(n:ℝ) := by exact_mod_cast hn1
    have hn0 : 0<n := by omega
    have hq := forest_t4_nominal_pos n hn0
    have hCap (f : ForestSixBoundedEmbed n c) :
        t4OriginalPositive n (forestSixSupport f)≤2*(t4Nominal n)^e := by
      by_cases hT : ∃ t : Offer,faceEdges t⊆forestSixSupport f
      · obtain ⟨t, ht⟩ := hT
        rw [forest_native_template_triangle_zero n _ t ht]
        positivity
      · have ht : ∀ t : Offer,¬faceEdges t⊆forestSixSupport f := fun t ht=>hT ⟨t,ht⟩
        have h := hn (forestSixSupport f) (forest_six_support_card f)
          (forest_six_support_complete f hLoop) ht (forestSixEmbedLabels f) (forest_six_support_endpoints f)
        have hh := (abs_lt.mp h).2
        have hR : t4OriginalPositive n (forestSixSupport f)/(t4Nominal n)^e≤2 := by
          linarith only [hh]
        exact (div_le_iff₀ (pow_pos hq e)).mp hR
    have hSum := sum_le_sum (s:=(univ:Finset (ForestSixBoundedEmbed n c))) (fun f _=>hCap f)
    rw [sum_const,nsmul_eq_mul,card_univ] at hSum
    have hv : (Fintype.card (ForestSixBoundedEmbed n c):ℝ)≤(n:ℝ)^v := by
      have hFn : Fintype.card (ForestSixBoundedEmbed n c)≤Fintype.card (SixPatternVertex c→Fin n) :=
        Fintype.card_le_of_injective (fun f : ForestSixBoundedEmbed n c=>f.toFun)
          (fun _ _ h=>Function.Embedding.ext (congrFun h))
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hFn
      exact_mod_cast hFn
    have hB : (n:ℝ)^v*(t4Nominal n)^e≤(n:ℝ)^(5/2:ℝ) := by
      have hPow := pow_le_pow_left₀ hq.le (forest_t4_nominal_le_half n hn0) e
      exact (mul_le_mul_of_nonneg_left hPow (by positivity)).trans (by
        simpa using (six_repeated_template_exponent (n:ℝ) 0 v e hn1' le_rfl he hRank))
    rw [forest_native_template_mean_sum n c hLoop]
    exact (hSum.trans (mul_le_mul_of_nonneg_right hv (by positivity))).trans
      ((show (n:ℝ)^v*(2*(t4Nominal n)^e)=2*((n:ℝ)^v*(t4Nominal n)^e) by ring).trans_le
        (mul_le_mul_of_nonneg_left hB (by norm_num)))
  · have hv : v≤2 := forest_single_edge_pattern_vertices_le (by omega)
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    refine (forest_native_template_mean_card_cap n c hLoop).trans ?_
    have hvc : (v:ℝ)≤5/2 := by
      have hh : (v:ℝ)≤2 := by exact_mod_cast hv
      linarith
    rw [←Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hn' hvc).trans (by nlinarith only [Real.rpow_nonneg (zero_le_one.trans hn') (5/2:ℝ)])

end
end JSP960.CriticalQuery.FixedSample

