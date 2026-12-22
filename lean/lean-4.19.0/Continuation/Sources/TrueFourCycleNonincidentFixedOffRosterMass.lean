module

public import TrueFourCycleForwardNativeRosterMass
public import TrueFourCycleNonincidentMaskedCalibration
public import TrueFourCycleOffFixedPaidMass
@[expose] public section
/-! At the actual accepted-step handoff, a satisfiable word has
deterministic row loss at most three. Calibrate its fixed ban using
any one witness of satisfiability, then bound its unconditional raw
clock mass. This is not a change to the clock law conditioned on that
witness or its good event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1200000 in
theorem eventually_native_masked_forward_fixed_off_roster_mass {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (full os : List Offer) (_hFull : ∀ T∈full,Eligible g T) (hinit : ∀ T∈os,Eligible g T)
      (d : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d) (B k : ℕ) (seen : Finset ℕ) (ξ n : ℕ),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      let β := (1+3*x^(-a/4))^2
      os.toFinset⊆full.toFinset →
      (∀ t,Eligible g t → t∈full.toFinset) →
      (∀ e : CutEdge g,(incidence (full.toFinset \ os.toFinset) e.val).card≤4) →
      (∀ e∈g.toFinset,e.1 < e.2) →
      (∀ e∈g.toFinset,e.2 < N) →
      (∀ e∈g.toFinset,|((edgeHitChoices full.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      0<D → 8*Real.exp 1*D≤k → k≤B →
      ∀ w (J : Finset (Fin n)),
      ((PriorityClockLaw.clockMeasure clockMeasure)
        ((fillOffClock (label i,false) 1) ⁻¹'
          nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ n w J)).toReal ≤
      (1+2*D)^J.card*(β*timeBudget D)^n/(n.factorial:ℝ) := by
  filter_upwards [eventually_nonincident_masked_forward_pairs_calibrate ha haε] with N hBase
  intro g full os hFull hinit d label i B k seen ξ n x H m₀ D β hIncluded hPool hMask hCanon hBound hRow hWheel hD hk hB w J
  classical
  have hβ : 1≤β := by
    unfold β
    have h0 := Real.rpow_nonneg (show 0≤x by dsimp [x]; positivity) (-a/4)
    nlinarith
  have hS : 0≤timeBudget D := by
    unfold timeBudget
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  by_cases hn : n=w.length
  rotate_left
  · simp only [nativeWordRoster,dite_eq_right hn,Set.preimage_empty,measure_empty,ENNReal.toReal_zero]
    positivity
  subst n
  by_cases hw : Nonempty (NativeForwardWord os label i w)
  rotate_left
  · have hEmpty : nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ w.length w J=∅ := by
      unfold nativeWordRoster
      split <;> rfl
    rw [hEmpty,Set.preimage_empty,measure_empty,ENNReal.toReal_zero]
    positivity
  let W := Classical.choice hw
  rw [NativeForwardWord.rosterEvent_eq_nativeWordRoster W]
  by_cases he : (W.rosterEvent B hinit k seen ξ J).Nonempty
  rotate_left
  · rw [Set.not_nonempty_iff_eq_empty.mp he,Set.preimage_empty,measure_empty,ENNReal.toReal_zero]
    positivity
  obtain ⟨r,hr⟩ := he
  let sub := (trimOffers os (forwardMixedBan (label i).val W.key)).toFinset
  have hRows : ∀ e : CutEdge g,(incidence (full.toFinset \ sub) e.val).card≤7 := by
    intro e
    have hAct : W.namedActive g r := hr.1.2.2.2.2.1
    have h3 : (incidence (os.toFinset \ sub) e.val).card≤3 := W.row_loss r hAct e.val
    have hSub : full.toFinset \ sub ⊆
        (full.toFinset \ os.toFinset) ∪ (os.toFinset \ sub) := by
      intro T hT
      obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hT
      by_cases ho : T∈os.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ho,hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf,ho⟩)
    refine (Finset.card_le_card (Finset.filter_subset_filter _ hSub)).trans ?_
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hMask e) h3)
  have hOne (j : Fin w.length) : (W.caller B hinit j).focus.card=1 := by
    change ({_} : Finset (HostEdge g)).card=1
    exact Finset.card_singleton _
  have hPriv := hBase g full os hFull hIncluded hinit w.length B k Unit (label i).val W.key (W.caller B hinit)
    hPool hCanon hBound hRow hWheel hRows hk (Or.inr (Nat.sub_le _ _ |>.trans hB))
    (forwardDecodedCaller_eligible B hinit _ W.inPool W.noRepeated) hOne
  let cert := (fillOffClock (label i,false) 1) ⁻¹' W.rosterEvent B hinit k seen ξ J
  have hDepth (j : Fin w.length) :
      k+((nextCall (W.caller B hinit j,W.key j)).history.back.length)≤B+1 := by
    change k+(((W.key j)::(W.caller B hinit j).history.back).take B).length≤B+1
    rw [show (W.caller B hinit j).history.back=[] from rfl,List.length_take,List.length_cons,List.length_nil]
    exact Nat.add_le_add hB (Nat.min_le_right B 1)
  have hLe := off_fixed_two_raw_retained_paid_forward hinit (label i) false 1 W.key
    (fun j=>nextCall (W.caller B hinit j,W.key j))
    (fun j he=>W.key_away j (congrArg Subtype.val he))
    (W.world B hinit k) J k hDepth (fun _=>rfl) cert
    (fun x hx=>hx.2) D hD (ENNReal.ofReal β)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hβ) hPriv
  have hFin : (w.length.factorial:ℝ≥0∞)≠0 := by positivity
  have hz : ((ENNReal.ofReal β)^w.length*(ENNReal.ofReal (1+2*D))^J.card) *
      (ENNReal.ofReal (timeBudget D))^w.length*((w.length.factorial : ℝ≥0∞)⁻¹)≠⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (ENNReal.inv_ne_top.mpr hFin)
  have hReal := ENNReal.toReal_mono hz hLe
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hS,
    ENNReal.toReal_ofReal (show 0≤β by linarith),
    ENNReal.toReal_ofReal (show 0≤1+2*D by linarith),ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hReal
  rw [mul_pow,div_eq_mul_inv]
  simpa [mul_comm,mul_left_comm,mul_assoc] using hReal

end
end JSP960.TrueFourCycle
