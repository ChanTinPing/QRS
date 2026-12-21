module

public import BookPrivateCavityLocalLinks
public import BookSingleSurvivalPreparedCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CandidateIntegral JSP960.BookSingleSurvival.CandidateMarginal
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem normalizedTime_inverse {D t : ℝ} (hD : 0 < D) (ht : t ∈ Icc 0 1) :
    let s := Real.log (1 + 2*D*t)/2
    s ∈ Icc 0 (normalizedFinalTime D) ∧ thinTime D s = t ∧ Real.exp (-s) = benchmark D t := by
  let s := Real.log (1 + 2*D*t)/2
  have ha : 0 < 1 + 2*D*t := by have := ht.1; positivity
  have hA : 1 ≤ 1 + 2*D*t := by nlinarith [mul_nonneg hD.le ht.1]
  have hB : 1 + 2*D*t ≤ 1+2*D := by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr ht.2)]
  have hs : s ∈ Icc 0 (normalizedFinalTime D) := by
    constructor
    · exact div_nonneg (Real.log_nonneg hA) (by norm_num)
    · exact div_le_div_of_nonneg_right (Real.log_le_log ha hB) (by norm_num)
  refine ⟨hs,?_,?_⟩
  · unfold thinTime
    change (Real.exp (2*s)-1)/(2*D) = t
    rw [show 2*s = Real.log (1+2*D*t) by dsimp [s]; ring,Real.exp_log ha]
    field_simp [hD.ne']
    ring
  · rw [benchmark_eq_exp ha]
    congr 1

    ring

theorem benchmark_decreasing_to_final {D t : ℝ} (hD : 0 ≤ D) (ht : t ∈ Icc 0 1) :
    benchmark D 1 ≤ benchmark D t := by
  unfold benchmark
  apply inv_anti₀ (Real.sqrt_pos.2 (by have := ht.1; positivity))
  apply Real.sqrt_le_sqrt
  nlinarith [mul_nonneg hD (sub_nonneg.mpr ht.2)]

variable {E T : Type} [Fintype E] [Fintype T] [DecidableEq T]

theorem cavity_omit_uniform_upper (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {D α : ℝ} (hD : 0 < D) (hα : α < 1)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (e : E) (a : T) (ha : a ∈ C.offers e) {t : ℝ} (ht : t ∈ Icc 0 1) :
    C.omit (extendMap M) e a t ≤ (Real.exp α/(1-α))*benchmark D t ∧
    extendMap M e a t ≤ α := by
  let s := Real.log (1 + 2*D*t)/2
  obtain ⟨hs,hTime,hBench⟩ := normalizedTime_inverse hD ht
  change s ∈ _ at hs
  change thinTime D s = t at hTime
  change Real.exp (-s) = benchmark D t at hBench
  let i : C.Mark := ⟨(e,a),ha⟩
  have hu : extendMap M e a t ≤ α := by
    have h0 := norm_le_pi_norm (incU C M D s) i
    have hu : incU C M D s i = extendMap M e a t := by simp [incU,i,hTime]
    rw [hu,Real.norm_eq_abs] at h0
    exact (le_abs_self _).trans (h0.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hwin s hs)))
  refine ⟨?_,hu⟩
  have hz := norm_le_pi_norm (incZ C M D s) e
  rw [Real.norm_eq_abs] at hz
  have hz' : incZ C M D s e ≤ α :=
    (le_abs_self _).trans (hz.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (hwin s hs)))
  have hq := exp_logRatio C (extendMap M) D e s
    (extendMap_survive_positive C M hM hV hchild e _)
  have hExpand : C.survive (extendMap M) e t = Real.exp (incZ C M D s e) * benchmark D t := by
    have he : Real.exp (incZ C M D s e) = C.survive (extendMap M) e t * Real.exp s := by
      simpa [incZ,hTime] using hq
    rw [← hBench, Real.exp_neg, he, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have hp : 0 ≤ C.omit (extendMap M) e a t := by
    unfold Catalog.omit
    exact Finset.prod_nonneg fun b _ =>
      sub_nonneg.mpr ((limitHit_bounds C M hM ⟨t,ht⟩ e b).2.trans ht.2)
  have hh : (1-α)*C.omit (extendMap M) e a t ≤ Real.exp α * benchmark D t := by
    calc
      _ ≤ (1-extendMap M e a t)*C.omit (extendMap M) e a t :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hu _) hp
      _ = _ := (survive_eq_mul_omit C (extendMap M) ha t).symm
      _ ≤ _ := by
        rw [hExpand]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz') (benchmark_pos hD.le ht.1).le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hα)).mpr
  simpa [mul_comm] using hh


noncomputable def depthEnvelope (B : ℝ) (n : ℕ) : ℝ :=
  (2*B)^n / (Nat.factorial (n+1) : ℝ)

theorem finite_omit_error (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow,(E × T) → ℝ)) (hM : Tendsto C.depthMap atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B)
    (n : ℕ) (e : E) (p : T) {t : ℝ} (ht : t ∈ Icc 0 1) :
    |C.omit (C.depthHit n) e p t - C.omit (extendMap M) e p t| ≤ B * depthEnvelope B n := by
  have hδ : 0 ≤ depthEnvelope B n := by unfold depthEnvelope; positivity
  unfold Catalog.omit
  refine (abs_prod_sub_prod_le _ _ _ ?_ ?_).trans ?_
  · intro a _
    have hb := depthHit_bounds C n e a t ht
    constructor <;> linarith [ht.2]
  · intro a _
    have hb := limitHit_bounds C M hM ⟨t,ht⟩ e a
    constructor <;> linarith [ht.2]
  · calc
      _ ≤ ∑ _a ∈ (C.offers e).erase p, depthEnvelope B n := by
        apply Finset.sum_le_sum
        intro a _
        rw [show 1 - C.depthHit n e a t - (1 - extendMap M e a t) =
          extendMap M e a t - C.depthHit n e a t by ring]
        refine (depthHit_limit_error C M hM hV hB₀ hB n e a t ht).trans ?_
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
      _ = (((C.offers e).erase p).card : ℝ) * depthEnvelope B n := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))).trans (hB e)) hδ

omit [Fintype E] [Fintype T] in
theorem bounded_finite_omit (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (p : T) {t : ℝ} (ht : t ∈ Icc 0 1) :
    0 ≤ C.omit (C.depthHit n) e p t := by
  unfold Catalog.omit
  exact Finset.prod_nonneg fun a _ => sub_nonneg.mpr ((depthHit_bounds C n e a t ht).2.trans ht.2)


section Actual
open JSP960.BookSingleSurvival.OffPathEnvelope

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem physical_pair_exact (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e f : CutEdge g) (p : CutFace os.toFinset)
    (hne : e ≠ f) (hFocus : c.focus = {e,f}) (hParent : c.parent = some p)
    (hSup : supportedFocus c) (n : ℕ) (hCap : n = 0 ∨ c.history.back.length + (n-1) ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let C := physicalCatalog g os.toFinset hw
    (callMass c n t).toReal =
      C.omit (C.depthHit n) e p t * C.omit (C.depthHit n) f p t := by
  classical
  let C := physicalCatalog g os.toFinset hw
  have hh := physical_eager_probability hw n c hSup hCap t ht
  change (callMass c n t).toReal = _
  unfold callMass
  rw [hh,physicalTapePass,hFocus,hParent,Finset.prod_insert (by simpa using hne),
    Finset.prod_singleton, ENNReal.toReal_mul,tape_survival_omit C n e p t ht,
    tape_survival_omit C n f p t ht,
    ENNReal.toReal_ofReal (bounded_finite_omit C n e p ht),
    ENNReal.toReal_ofReal (bounded_finite_omit C n f p ht)]

theorem physical_pair_calibrated (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e f : CutEdge g) (p : CutFace os.toFinset)
    (hne : e ≠ f) (hFocus : c.focus = {e,f}) (hParent : c.parent = some p)
    (hSup : supportedFocus c) (n : ℕ) (hCap : n = 0 ∨ c.history.back.length + (n-1) ≤ L)
    (C : Catalog (E := CutEdge g) (T := CutFace os.toFinset)) (hC : C = physicalCatalog g os.toFinset hw)
    (M : C(ClockWindow, (CutEdge g × CutFace os.toFinset) → ℝ))
    (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {D α B γ : ℝ} (hD : 0 < D) (hα : α < 1) (hB₀ : 0 ≤ B)
    (hB : ∀ e, (C.offers e).card ≤ B)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (hγ : 0 ≤ γ) (hγsq : γ^2 ≤ (9:ℝ)/8)
    (hdepth : Real.exp α/(1-α) + B*depthEnvelope B n / benchmark D 1 ≤ γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (callMass c n t).toReal ≤ (9:ℝ)/8 * weight D t := by
  subst C
  let C := physicalCatalog g os.toFinset hw
  have hs : ∀ j ∈ c.focus, j.1 ∈ p.1.edges.toFinset := by
    simpa [supportedFocus,hParent,faceEdges] using hSup
  have hpa (j : CutEdge g) (hj : j ∈ c.focus) : p ∈ C.offers j :=
    (mem_physicalCatalog g os.toFinset hw p j).mpr (hs j hj)
  have hlimit (j : CutEdge g) (hj : j ∈ c.focus) :
      C.omit (C.depthHit n) j p t ≤ γ * benchmark D t := by
    have hh := (cavity_omit_uniform_upper C M hM hV hchild hD hα hwin j p (hpa j hj) ht).1
    have heq := (abs_le.mp (finite_omit_error C M hM hV hB₀ hB n j p ht)).2
    have hq := benchmark_pos hD.le ht.1
    have hq1 := benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)
    have hp : B*depthEnvelope B n / benchmark D 1 * benchmark D t ≥ B*depthEnvelope B n := by
      rw [ge_iff_le, div_mul_eq_mul_div]
      apply (le_div_iff₀ hq1).mpr
      exact mul_le_mul_of_nonneg_left (benchmark_decreasing_to_final hD.le ht)
        (by unfold depthEnvelope; positivity)
    have hmul := mul_le_mul_of_nonneg_right hdepth hq.le
    rw [add_mul] at hmul
    linarith
  have he := hlimit e (by rw [hFocus]; simp)
  have hf := hlimit f (by rw [hFocus]; simp)
  rw [physical_pair_exact hw c e f p hne hFocus hParent hSup n hCap ht]
  calc
    _ ≤ (γ * benchmark D t)^2 := by
      rw [pow_two]
      exact mul_le_mul he hf (bounded_finite_omit C n f p ht) (by
        exact mul_nonneg hγ (benchmark_pos hD.le ht.1).le)
    _ ≤ _ := by
      rw [mul_pow, show weight D t = benchmark D t^2 from
        (benchmark_sq hD.le ht.1).symm]
      exact mul_le_mul_of_nonneg_right hγsq (sq_nonneg _)


set_option maxHeartbeats 500000 in
theorem physical_fail_exact (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e : CutEdge g) (a : CutFace os.toFinset)
    (hSup : supportedFocus c) (he : e ∈ c.focus) (ha : a ∈ hostPrivateOffers hw c e)
    (n : ℕ) (hCap : c.history.back.length + n ≤ L)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let C := physicalCatalog g os.toFinset hw
    (failMass (c,a) n t).toReal = 1 - C.depthHit (n+1) e a t := by
  classical
  let C := physicalCatalog g os.toFinset hw
  let d := nextCall (c,a)
  let S := {q : Address Root g os L // q ≠ (c,a)}
  have hpi (i j : Fintype S) :
      @Measure.pi S (fun _ => ℝ) i _ (fun _ => clockMeasure) =
        @Measure.pi S (fun _ => ℝ) j _ (fun _ => clockMeasure) := by
    cases Subsingleton.elim i j
    rfl
  have hfocus : d.focus = {C.left e a, C.right e a} := eager_child_focus hw c hSup e he a ha
  have hp : d.parent = some a := rfl
  have hne : C.left e a ≠ C.right e a :=
    (cutCatalog_children _ _ _ _ _ ((mem_physicalFace g os.toFinset hw a e).mpr
      ((in_hostPrivateOffers hw c e a).mp ha).2)).2
  have hcapNext : n = 0 ∨ d.history.back.length + (n-1) ≤ L := by
    have hh := next_history_length_bound c a
    change d.history.back.length ≤ c.history.back.length + 1 at hh
    omega
  have hFinish := branch_mass_of_child_masses C n e a t ht (by
    intro b x hx
    exact tape_survival_omit C n b a x hx)
  rw [failMass,raw_failure_complement clockMeasure (c,a) n hCap t,
    clock_restrict_strict_eq t ht]
  have hh := paired_hit_mass clockMeasure (C.privateTapeLaw n (C.left e a) (some a))
    (C.privateTapeLaw n (C.right e a) (some a)) (C.childEvent n (C.left e a) a)
    (C.childEvent n (C.right e a) a) t (measurable_tape_survival C n _ _)
    (measurable_tape_survival C n _ _)
  unfold Catalog.branchLaw at hFinish
  rw [hh] at hFinish
  have hInt : (∫⁻ x in Ioc 0 t, (Measure.pi (fun _ : {q : Address Root g os L // q ≠ (c,a)} =>
      clockMeasure)) {rest | childPass (c,a) n x rest} ∂clockMeasure) =
      ENNReal.ofReal (C.depthHit (n+1) e a t) := by
    rw [← hFinish]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := clockMeasure) (measurableSet_Ioc (a := (0:ℝ)) (b := t))] with x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le,hx.2.trans ht.2⟩
    have hh := child_full_tape_marginal clockMeasure (c,a) n hCap x
    have hmass := physical_eager_probability hw n d (eager_child_supported c a) hcapNext x hx'
    rw [hmass] at hh
    calc
      _ = physicalTapePass hw d n x := by
        rw [← hh]
        refine congrArg (fun μ : Measure (S → ℝ) => μ {rest | childPass (c,a) n x rest}) ?_
        apply hpi
      _ = _ := by
        unfold physicalTapePass
        rw [hfocus,hp,Finset.prod_insert (by simpa using hne), Finset.prod_singleton]
        rfl
  have hh' : (1 - (∫⁻ x in Ioc 0 t,
      (Measure.pi (fun _ : {q : Address Root g os L // q ≠ (c,a)} => clockMeasure))
        {rest | childPass (c,a) n x rest} ∂clockMeasure)).toReal =
        1 - C.depthHit (n+1) e a t := by
    rw [hInt, ENNReal.toReal_sub_of_le, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (depthHit_bounds C (n+1) e a t ht).1]
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((depthHit_bounds C (n+1) e a t ht).2.trans ht.2)
    · exact ENNReal.one_ne_top
  refine Eq.trans ?_ hh'
  refine congrArg (fun μ : Measure (S → ℝ) =>
    (1 - (∫⁻ x in Ioc 0 t, μ {rest | childPass (c,a) n x rest} ∂clockMeasure)).toReal) ?_
  apply hpi





theorem physical_fail_calibrated (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (c : Call Root g os L) (e : CutEdge g) (a : CutFace os.toFinset)
    (hSup : supportedFocus c) (he : e ∈ c.focus) (ha : a ∈ hostPrivateOffers hw c e)
    (n : ℕ) (hCap : c.history.back.length + n ≤ L)
    (C : Catalog (E := CutEdge g) (T := CutFace os.toFinset)) (hC : C = physicalCatalog g os.toFinset hw)
    (M : C(ClockWindow, (CutEdge g × CutFace os.toFinset) → ℝ))
    (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    {D α B : ℝ} (hD : 0 < D) (hB₀ : 0 ≤ B) (hB : ∀ e, (C.offers e).card ≤ B)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (hdepth : α + depthEnvelope B (n+1) ≤ 1/4)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (3:ℝ)/4 ≤ (failMass (c,a) n t).toReal := by
  subst C
  let C := physicalCatalog g os.toFinset hw
  have haa : a ∈ C.offers e :=
    (mem_physicalCatalog g os.toFinset hw a e).mpr ((in_hostPrivateOffers hw c e a).mp ha).2
  let i : C.Mark := ⟨(e,a),haa⟩
  let s := Real.log (1+2*D*t)/2
  obtain ⟨hs,htime,_⟩ := normalizedTime_inverse hD ht
  change s ∈ _ at hs
  change thinTime D s = t at htime
  have hu : extendMap M e a t ≤ α := by
    have h := norm_le_pi_norm (incU C M D s) i
    have heq : incU C M D s i = extendMap M e a t := by simp [incU,i,htime]
    rw [heq,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hwin s hs)))
  have herr := (abs_le.mp (depthHit_limit_error C M hM hV hB₀ hB (n+1) e a t ht)).1
  have hErr : (2*B)^(n+1) * t^(n+1+1) / (Nat.factorial (n+1+1):ℝ) ≤ depthEnvelope B (n+1) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2))
      (Nat.cast_nonneg _)
  rw [physical_fail_exact hw c e a hSup he ha n hCap ht]
  linarith

end Actual

end JSP960.BookPrivateCavity

