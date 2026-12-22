module

public import TrueFourCycleNativeInitialDecodedEvent
@[expose] public section

/-! A fixed decoded code is either geometrically valid or has
empty charged event. The genuine retained-pair/singleton price
then depends only on its paid count. Returning to total marked
length loses at most the predeclared three unpaid marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped List ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B L k d : ℕ}

section
variable (ban : Finset Offer) (v : ℕ) (vs : Fin (L+1)↪ℕ) (τ : Fin L→OfferType os)
local notation "Code" => EffectiveInitialMarkedCodes g os B ban v vs k
local notation "KAddr" => Address Unit g (trimOffers os ban) B

def decodedInitialPrivatePort (fallback : HostEdge g) (code : Code) : HostEdge g :=
  match code.2.2 with
  | .inl _ => fallback
  | .inr z => z.1.val

theorem decoded_private_word_all_sites_keep_attachment
    (e : HostEdge g) (c : Call Unit g (trimOffers os ban) B) (word : List (OfferType (trimOffers os ban))) :
    ∀ p∈decodePrivateRoute e c word,p.1=e := by
  induction word generalizing c with
  | nil => simp [decodePrivateRoute]
  | cons T tail ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · rfl
    · exact ih _ _ hp

theorem decoded_initial_private_sites_use_the_unique_port (fallback : HostEdge g) (code : Code)
    (j : DecodedInitialPrivateSlots ban v vs code) :
    (decodedInitialPrivatePath ban v vs code)[j.val].1=decodedInitialPrivatePort ban v vs fallback code := by
  have hm := List.getElem_mem j.val.isLt
  unfold decodedInitialPrivatePath at hm ⊢
  unfold decodedInitialPrivatePort
  split
  next h =>
    have h' : (decodedInitialPrivatePath ban v vs code).length=0 := by
      simp [decodedInitialPrivatePath,h]
    have := j.val.isLt
    omega
  next e h =>
    -- Rewrite only the list, keeping the tied ordinal unchanged.
    have hVal : (decodedInitialPrivatePath ban v vs code)[j.val]∈
        decodePrivateRoute e.1.val (rootCall (L:=B) () {e.1.val}) e.2.val := by
      have hEqual : decodedInitialPrivatePath ban v vs code=
          decodePrivateRoute e.1.val (rootCall (L:=B) () {e.1.val}) e.2.val := by
        simp [decodedInitialPrivatePath,h]
      exact Eq.mp (congrArg (fun w : List (PrivateMember g (trimOffers os ban) B)=>
        (decodedInitialPrivatePath ban v vs code)[j.val]∈w) hEqual) (List.getElem_mem j.val.isLt)
    exact decoded_private_word_all_sites_keep_attachment ban e.1.val _ _ _ hVal

structure ValidDecodedInitialClockLayout (fallback : HostEdge g) (code : Code) (q : ℕ) : Prop where
  named_unique : Function.Injective (decodedInitialTags v vs code.2.1)
  private_cat : ∀ j : DecodedInitialPrivateSlots ban v vs code,
    let a : KAddr := (decodedInitialPrivatePath ban v vs code)[j.val].2
    a∈catalog a.1 ∧ supportedFocus a.1
  private_positive_depth : ∀ j : DecodedInitialPrivateSlots ban v vs code,
    0<(callStem (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2)).length
  private_terminal : ∀ j : DecodedInitialPrivateSlots ban v vs code,
    callStem (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2)<+:
      decodedInitialTerminal ban v vs code (decodedInitialPrivatePort ban v vs fallback code)
  private_stem_unique : Function.Injective (fun j : DecodedInitialPrivateSlots ban v vs code=>
    (callStem (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2)).length)
  cap_root : q≤B
  cap_private : ∀ j : DecodedInitialPrivateSlots ban v vs code,
    (nextCall (decodedInitialPrivatePath ban v vs code)[j.val].2).history.back.length+q≤B
  pin_unique : Function.Injective (decodedInitialMarkKey ban v vs τ code)
  pin_terminal : ∀ p f z,decodedInitialMarkKey ban v vs τ code p=.inr (f,z) →
    addressGateWord z<+:decodedInitialTerminal ban v vs code f
  paid_le_full : Fintype.card (DecodedInitialChartMarks ban v vs code)≤L+k
  paid_loss_le_three : L+k-Fintype.card (DecodedInitialChartMarks ban v vs code)≤3

def chargedInitialDecodedEvent (fallback : HostEdge g) (code : Code)
    (num : EffectiveScopedBase g os B ban≃Fin d) (target : Fin d) (q : ℕ) :
    Set (ScopeKeys g os B ban Bool→ℝ) := by
  classical
  exact if ValidDecodedInitialClockLayout ban v vs τ fallback code q then
    decodedInitialPaidEvent ban v vs τ code num target q else ∅

set_option maxHeartbeats 6700000 in
theorem charged_initial_decoded_code_mass
    (fallback : HostEdge g) (code : Code) (q : ℕ)
    (num : EffectiveScopedBase g os B ban≃Fin d) (target : Fin d)
    (hw : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (D : ℝ) (hD : 65536≤D)
    (hC : let C := physicalCatalog g (trimOffers os ban).toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s)
    (hS : ∀ (e : HostEdge g) (s : ℝ),s∈Icc (0:ℝ) 1 →
      (callMass (rootCall (os:=trimOffers os ban) (L:=B) e {e}) (q+1) s).toReal≤2*benchmark D s) :
    let α := 48*paidWindowMass D 1
    ((PriorityClockLaw.clockMeasure clockMeasure)
      (chargedInitialDecodedEvent ban v vs τ fallback code num target q)).toReal≤
      D^3*((L+k+1:ℕ):ℝ)^3*(α^(L+k)/((L+k).factorial:ℝ)) := by
  classical
  intro α
  unfold chargedInitialDecodedEvent
  by_cases hg : ValidDecodedInitialClockLayout ban v vs τ fallback code q
  · rw [ite_eq_left hg]
    let e := decodedInitialPrivatePort ban v vs fallback code
    let a (j : DecodedInitialPrivateSlots ban v vs code) := (decodedInitialPrivatePath ban v vs code)[j.val].2
    let tag : DecodedInitialNamedSlots ban v vs code×Bool↪HostEdge g :=
      ⟨decodedInitialTags v vs code.2.1,hg.named_unique⟩
    let p := decodedInitialMarkKey ban v vs τ code
    let pin : DecodedInitialChartMarks ban v vs code↪EffectiveScopedBase g os B ban := ⟨p,hg.pin_unique⟩
    let sel (j : DecodedInitialChartMarks ban v vs code) :=
      decodedInitialSelector ban v vs code num target (decodedInitialLane ban v vs code j)
    let m := Fintype.card (DecodedInitialChartMarks ban v vs code)
    have heq (j : DecodedInitialChartRows ban v vs code) :
        decodedInitialRow ban v vs code j=initialFreshRows ban tag e a j := by
      cases j with
      | inl j => rfl
      | inr j =>
        change attachCallTag (decodedInitialPrivatePath ban v vs code)[j.val].1 (nextCall (a j))=
          attachCallTag e (nextCall (a j))
        rw [decoded_initial_private_sites_use_the_unique_port ban v vs fallback code j]
    have hBound := actual_initial_chart_bound_from_calibrated_physical_rows ban hw tag e a
      hg.private_cat (decodedInitialTerminal ban v vs code) hg.private_positive_depth hg.private_terminal
      hg.private_stem_unique q hg.cap_root hg.cap_private pin hg.pin_terminal
      (fun j=>sel j (pin j))
      (fun j z=>sel (decodedInitialSrc ban v vs code j) (.inr (z.1.root,unitAddressOfTagged z)))
      (decodedInitialMarkDirection ban v vs code) (decodedInitialMarkRank ban v vs code)
      D (by linarith) hC hS
    have hMon : (PriorityClockLaw.clockMeasure clockMeasure) (decodedInitialPaidEvent ban v vs τ code num target q)≤
        (ENNReal.ofReal α)^m * (m.factorial:ℝ≥0∞)⁻¹ := by
      refine (measure_mono ?_).trans hBound
      intro x hx
      unfold decodedInitialPaidEvent at hx
      exact ⟨hx.1,hx.2.1,hx.2.2.1,fun j=>by
        simpa [heq j,decodedInitialSrc,pin,p,sel] using hx.2.2.2 j⟩
    have hFin : (ENNReal.ofReal α)^m * (m.factorial:ℝ≥0∞)⁻¹≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero m))
    have hReal := ENNReal.toReal_mono hFin hMon
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (actual_initial_chart_clock_parameter hD).1.le] at hReal
    rw [←div_eq_mul_inv] at hReal
    exact hReal.trans (actual_paid_clock_budget_with_three_omissions (L+k) m
      hg.paid_le_full hg.paid_loss_le_three hD)
  · rw [ite_eq_right hg,measure_empty,ENNReal.toReal_zero]
    have hα : 0<α := (actual_initial_chart_clock_parameter hD).1
    have hD' : 0<D := by linarith
    exact mul_nonneg (mul_nonneg (pow_nonneg hD'.le _) (by positivity))
      (div_nonneg (pow_nonneg hα.le _) (by positivity))

end

end
end JSP960.TrueFourCycle

