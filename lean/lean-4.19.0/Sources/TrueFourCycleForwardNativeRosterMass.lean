module

public import TrueFourCycleForwardNativeWordEvent
public import TrueFourCycleForwardBoundedMoment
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

namespace NativeForwardWord
variable {d B : ℕ} {os : List Offer} {label : Fin d ≃ OfferType os} {i : Fin d}
variable {w : List (ForwardArm×Offer)} {g : Graph}

instance : Subsingleton (NativeForwardWord os label i w) where
  allEq a b := by cases a; cases b; rfl

def rosterEvent (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (k : ℕ) (seen : Finset ℕ) (ξ : ℕ)
    (J : Finset (Fin w.length)) : Set (OfferType os×Bool→ℝ) :=
  W.event B hinit k seen ξ ∩ forwardRawOmissionFiber (label i).val W.key
    (fun j => nextCall (W.caller B hinit j,W.key j)) (W.world B hinit k) J k

theorem event_is_roster_cover (W : NativeForwardWord os label i w) (B : ℕ)
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (k : ℕ) (seen : Finset ℕ) (ξ : ℕ)
    (hCanonical : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges (label i).val⊆within seen g.toFinset) :
    W.event B hinit k seen ξ⊆⋃ J∈forwardOmissionChoices w.length (38*ξ),
      W.rosterEvent B hinit k seen ξ J := by
  intro r hr
  obtain ⟨J,hJ,rJ⟩ : ∃ J∈forwardOmissionChoices w.length (38*ξ),
      r∈forwardRawOmissionFiber (label i).val W.key
        (fun j => nextCall (W.caller B hinit j,W.key j)) (W.world B hinit k) J k := by
    have h := W.event_is_covered B hinit hg ho k seen ξ hCanonical hSeed hr
    simpa only [Set.mem_iUnion,exists_prop] using h
  exact Set.mem_iUnion.mpr ⟨J,Set.mem_iUnion.mpr ⟨hJ,hr,rJ⟩⟩

end NativeForwardWord

def nativeWordRoster {d : ℕ} {os : List Offer} {g : Graph}
    {label : Fin d ≃ OfferType os} {i : Fin d} (B : ℕ) (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (ξ n : ℕ)
    (w : List (ForwardArm×Offer)) (J : Finset (Fin n)) : Set (OfferType os×Bool→ℝ) := by
  classical
  exact if he : n=w.length then
      if hw : Nonempty (NativeForwardWord os label i w) then
        (Classical.choice hw).rosterEvent B hinit k seen ξ (J.map (finCongr he).toEmbedding)
      else ∅
    else ∅

theorem NativeForwardWord.rosterEvent_eq_nativeWordRoster
    {d : ℕ} {os : List Offer} {g : Graph} {label : Fin d ≃ OfferType os} {i : Fin d}
    {w : List (ForwardArm×Offer)}
    (W : NativeForwardWord os label i w) (B : ℕ) (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (ξ : ℕ) (J : Finset (Fin w.length)) :
    nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ w.length w J =
      W.rosterEvent B hinit k seen ξ J := by
  classical
  unfold nativeWordRoster
  rw [dite_eq_left rfl,dite_eq_left (Nonempty.intro W)]
  have h (V : NativeForwardWord os label i w) (he : w.length=w.length) :
      V.rosterEvent B hinit k seen ξ (J.map (finCongr he).toEmbedding)=
        W.rosterEvent B hinit k seen ξ J := by
    rw [Subsingleton.elim V W]
    have hJ : J.map (finCongr he).toEmbedding=J := by
      ext u
      simp [finCongr]
    rw [hJ]
  exact h _ _

set_option maxHeartbeats 1200000 in
theorem eventually_native_forward_roster_mass {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (os : List Offer) (hinit : ∀ T∈os,Eligible g T)
      (d : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d) (B k : ℕ) (seen : Finset ℕ) (ξ n : ℕ),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      let β := (1+3*x^(-a/4))^2
      (∀ t,Eligible g t → t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1 < e.2) →
      (∀ e∈g.toFinset,e.2 < N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      0<D → 8*Real.exp 1*D≤k → k≤B →
      ∀ w (J : Finset (Fin n)),
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ n w J)).toReal ≤
      (1+2*D)^J.card*(β*timeBudget D)^n/(n.factorial:ℝ) := by
  filter_upwards [eventually_mixed_forward_named_pairs_calibrate ha haε] with N hBase
  intro g os hinit d label i B k seen ξ n x H m₀ D β hPool hCanon hBound hRow hWheel hD hk hB w J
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
  · simp only [nativeWordRoster,dite_eq_right hn,measure_empty,ENNReal.toReal_zero]
    positivity
  subst n
  by_cases hw : Nonempty (NativeForwardWord os label i w)
  rotate_left
  · have hEmpty : nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ w.length w J=∅ := by
      unfold nativeWordRoster
      split <;> rfl
    rw [hEmpty,measure_empty,ENNReal.toReal_zero]
    positivity
  let W := Classical.choice hw
  rw [NativeForwardWord.rosterEvent_eq_nativeWordRoster W]
  by_cases he : (W.rosterEvent B hinit k seen ξ J).Nonempty
  rotate_left
  · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty,ENNReal.toReal_zero]
    positivity
  obtain ⟨r,hr⟩ := he
  have hRows : ∀ e : CutEdge g,(incidence (os.toFinset \
      (trimOffers os (forwardMixedBan (label i).val W.key)).toFinset) e.val).card≤3 := by
    intro e
    have hAct : W.namedActive g r := hr.1.2.2.2.2.1
    exact W.row_loss r hAct e.val
  have hOne (j : Fin w.length) : (W.caller B hinit j).focus.card=1 := by
    change ({_} : Finset (HostEdge g)).card=1
    exact Finset.card_singleton _
  have hPriv := hBase g os hinit w.length B k Unit (label i).val W.key (W.caller B hinit)
    hPool hCanon hBound hRow hWheel hRows hk (Or.inr (Nat.sub_le _ _ |>.trans hB))
    (forwardDecodedCaller_eligible B hinit _ W.inPool W.noRepeated) hOne
  have hMass := true_named_forward_each_roster_mass hinit (label i).val W.key (W.caller B hinit)
    (W.world B hinit k) J k hB (fun _ => rfl) D hD (ENNReal.ofReal β)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hβ) hPriv
  have hLe := (measure_mono (inter_subset_right (s:=W.event B hinit k seen ξ)
    (t:=forwardRawOmissionFiber (label i).val W.key
      (fun j => nextCall (W.caller B hinit j,W.key j)) (W.world B hinit k) J k))).trans hMass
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
  simpa [mul_comm,mul_left_comm,mul_assoc] using! hReal

end
end JSP960.TrueFourCycle
