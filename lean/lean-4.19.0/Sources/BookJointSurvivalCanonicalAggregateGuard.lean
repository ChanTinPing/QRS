module

public import BookJointSurvivalAllPairPoolStopped
public import BookJointSurvivalPhysicalAggregateFirst
@[expose] public section

/-! The extra all-pair pool guard costs a vanishing probability on
the actual rank. Its endpoint supplies the numerical pool input to
the lower first moment without conditioning on rare books. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly Filter
open scoped Topology
noncomputable section

def canonicalAggregateGuard (n : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  sharedEnhancedGuard n (canonicalBaseGuard n (a/4) ((n:ℝ)^(-a))) i G ∧
    ¬canonicalAllPairBad n (a/64) i G

def canonicalLowerPoolError (n : ℕ) (a : ℝ) : ℝ := (n:ℝ)^(-(a/64))+2/(n:ℝ)

theorem canonical_base_implies_live (n : ℕ) (a : ℝ) (i : ℕ) (G : Graph)
    (h : canonicalBaseGuard n (a/4) ((n:ℝ)^(-a)) i G) :
    canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G := by
  obtain ⟨hR,hi,hRow,_⟩ := h
  refine ⟨hi,hR,?_⟩
  intro e he
  have ⟨h1,h2⟩ := hRow e (List.mem_toFinset.mp he)
  rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking]
  unfold wheelCutDensity wheelCutMass
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem actual_guard_missing_refine_by_live (T : Finset Offer) (steps : ℕ) (g : Graph)
    (live strong bad : ℕ → Graph → Prop) (hS : ∀ i G, strong i G → live i G) :
    prob (actualRankLaw T) (fun r => !actualRankGate T steps g (fun i H => strong i H ∧ ¬bad i H) r) ≤
      prob (actualRankLaw T) (fun r => !actualRankGate T steps g strong r) +
      prob (actualRankLaw T) (fun r => actualRankGate T steps g live r &&
        !actualRankGate T steps g (fun i H => live i H ∧ ¬bad i H) r) := by
  apply (sharedEnhancedGuard_missing_probability T steps g strong bad).trans
  apply add_le_add_right _ _
  apply prob_mono_on
  intro r _ h
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at h ⊢
  obtain ⟨hs,hn⟩ := h
  have hm : actualRankGate T steps g live r = true := by
    simp only [actualRankGate,decide_eq_true_eq] at hs ⊢
    exact traceGood_pointwise_mono hS _ _ _ _ hs
  refine ⟨hm,?_⟩
  cases hT : actualRankGate T steps g (fun i H => live i H ∧ ¬bad i H) r
  · rfl
  · have hK := (actual_rank_gate_with_new_avoid T steps g live bad r).mp hT
    have hV := (actual_rank_gate_with_new_avoid T steps g strong bad r).mpr ⟨hs,hK.2⟩
    simp [hV] at hn

set_option maxHeartbeats 1000000 in
theorem eventually_canonical_allPair_loss {a : ℝ} (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅
        (fun z => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) z.index z.graph)
        (fun z => canonicalAllPairBad n (a/64) z.index z.graph)
        (lowerCommonSteps n) (physicalCompleteTrackingState n) ≤ 2/(n:ℝ) := by
  let b := a/64
  let η := sharedCutEta
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hb : b ≤ a/4 := by unfold b; linarith
  have hEta : 0 < η := sharedCutEta_lower_admissible.1
  have hEta1 : η ≤ 1/2 := by unfold η; norm_num [sharedCutEta]
  have hbEta : b < η := by linarith
  have hFall := (log_nat_pow_div_rpow_zero 1 (show 0 < 2*η-2*b by linarith)).eventually_lt_const
    (show (0:ℝ)<1/12288 by norm_num)
  filter_upwards [eventually_allPair_bad_from_live_rows ha haThin hb0 hb,hFall,
      eventually_ge_atTop (12:ℕ)] with n hQ hs hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let p := commonPrefixDensity n (lowerCommonSteps n)
  have hp : (n:ℝ)^(η-1/2) ≤ p :=
    (integer_cut_polynomial_corridor hEta.le hEta1 hn).1
  have hp0 : 0 ≤ p := (Real.rpow_nonneg hn0.le _).trans hp
  have hSq : (n:ℝ)^(2*η-1) ≤ p^2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le (η-1/2)) hp 2
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,
      show (η-1/2)*(2:ℕ)=2*η-1 by push_cast; ring] at h
    exact h
  have hScale : (n:ℝ)^(2*η-2*b)/4096 ≤ ((n:ℝ)^(1-b))^2*p^2/(64*(64*(n:ℝ))) := by
    have h := mul_le_mul_of_nonneg_left hSq (sq_nonneg ((n:ℝ)^(1-b)))
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_add hn0,
      show (1-b)*(2:ℕ)+(2*η-1)=1+(2*η-2*b) by push_cast; ring,
      Real.rpow_add hn0,Real.rpow_one] at h
    have hf : (n:ℝ)^((1-b)*(2:ℕ)) = ((n:ℝ)^(1-b))^2 := by
      rw [Real.rpow_mul hn0.le,Real.rpow_natCast]
    rw [hf] at h
    apply (le_div_iff₀ (show 0 < 64*(64*(n:ℝ)) by positivity)).mpr
    convert h using 1
    ring
  have ht : 3*Real.log (n:ℝ) ≤ (n:ℝ)^(2*η-2*b)/4096 := by
    change (Real.log (n:ℝ))^1/(n:ℝ)^(2*η-2*b) < 1/12288 at hs
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp hs
    rw [pow_one] at h
    linarith
  have hCard : ((physicalCompleteEdges n).card:ℝ) ≤ (n:ℝ)^2 := by
    rw [physicalCompleteEdges_card,Nat.cast_choose_two]
    nlinarith [sq_nonneg (n:ℝ)]
  have hEx : Real.exp (-(((n:ℝ)^(1-b))^2*p^2/(64*(64*(n:ℝ))))) ≤ Real.exp (-3*Real.log (n:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [ht.trans hScale])
  apply hQ.trans
  have hExpEq : Real.exp (-3*Real.log (n:ℝ)) = ((n:ℝ)^3)⁻¹ := by
    rw [show -3*Real.log (n:ℝ) = -(3*Real.log (n:ℝ)) by ring,Real.exp_neg,
      show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log hn0]
  have hEx' : Real.exp (-((n:ℝ)^(1-b))^2*p^2/(64*(64*(n:ℝ)))) ≤ Real.exp (-3*Real.log (n:ℝ)) := by
    convert hEx using 1
    ring
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hCard (show (0:ℝ) ≤ 2 by norm_num)) hEx'
    (Real.exp_nonneg _) (by positivity)).trans_eq (by rw [hExpEq]; field_simp)

set_option maxHeartbeats 1000000 in
theorem canonical_terminal_pool_corridor {n : ℕ} (hn : 12 ≤ n) (a : ℝ) (G : Graph)
    (h : ¬canonicalAllPairBad n (a/64) (lowerCommonSteps n) G) :
    ∀ x ∈ Finset.range n, ∀ y ∈ Finset.range n, x ≠ y →
      (1-canonicalLowerPoolError n a)*lowerCommonD n ≤
        ((allPairWedges (physicalCompleteOffers n) G (edge x y)).card:ℝ) ∧
      ((allPairWedges (physicalCompleteOffers n) G (edge x y)).card:ℝ) ≤
        (1+canonicalLowerPoolError n a)*lowerCommonD n := by
  intro x hx y hy hxy
  let b := a/64
  let P := commonPrefixDensity n (lowerCommonSteps n)
  let D := lowerCommonD n
  let C := ((allPairWedges (physicalCompleteOffers n) G (edge x y)).card:ℝ)
  let S := (n:ℝ)^(1-b)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hη0 := sharedCutEta_lower_admissible.1.le
  have hη1 : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  have hp : 0 < P :=
    (Real.rpow_pos_of_pos hn0 _).trans_le (integer_cut_polynomial_corridor hη0 hη1 hn).1
  have he : edge x y ∈ physicalCompleteEdges n := by
    have hxN := Finset.mem_range.mp hx
    have hyN := Finset.mem_range.mp hy
    apply mem_physicalCompleteEdges.mpr
    unfold edge
    by_cases hxy' : x ≤ y
    · simp [min_eq_left hxy',max_eq_right hxy',lt_of_le_of_ne hxy' hxy,hyN]
    · have hyx' := le_of_not_ge hxy'
      simp [min_eq_right hyx',max_eq_left hyx',lt_of_le_of_ne hyx' hxy.symm,hxN]
  have hh : |C/P^2-((n:ℝ)-2)| ≤ S := by
    have hNo : ¬S ≤ |C/P^2-((n:ℝ)-2)| := by
      intro hh
      apply h
      refine ⟨edge x y,he,le_rfl,?_⟩
      rw [physical_complete_allPair_card he,Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_ofNat]
      exact hh
    exact (lt_of_not_ge hNo).le
  have hAbs : |C/P^2-(n:ℝ)| ≤ S+2 := by
    rw [show C/P^2-(n:ℝ)=(C/P^2-((n:ℝ)-2))+(-2) by ring]
    simpa only [abs_neg,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)] using
      (abs_add_le (C/P^2-((n:ℝ)-2)) (-2)).trans (add_le_add_left hh (|(-2:ℝ)|))
  have hEq : D = (n:ℝ)*P^2 := rfl
  have hC : |C-D| ≤ canonicalLowerPoolError n a*D := by
    have h := mul_le_mul_of_nonneg_right hAbs (sq_nonneg P)
    have hh : (C/P^2-(n:ℝ))*P^2 = C-(n:ℝ)*P^2 := by field_simp [hp.ne']
    have h' : |C-(n:ℝ)*P^2| ≤ (S+2)*P^2 := by
      rw [←hh,abs_mul,abs_of_nonneg (sq_nonneg P)]
      exact h
    rw [hEq]
    have hPow : (n:ℝ)*(n:ℝ)^(-b) = S := by
      calc
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-b) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hn0]; congr 1
    have hScalar : canonicalLowerPoolError n a*((n:ℝ)*P^2) = (S+2)*P^2 := by
      unfold canonicalLowerPoolError
      change ((n:ℝ)^(-b)+2/(n:ℝ))*((n:ℝ)*P^2) = _
      rw [←hPow]; field_simp [hn0.ne']
    exact h'.trans_eq hScalar.symm
  exact ⟨by linarith only [(abs_le.mp hC).1],by linarith only [(abs_le.mp hC).2]⟩

end
end JSP960.BookJointSurvival.Timeline
