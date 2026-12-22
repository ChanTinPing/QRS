module

public import TrueFourCycleSameMOrdinaryWindowActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostGoodMean
@[expose] public section

/-! Outer finite-ring bookkeeping for a thick/ thin handoff. This file
does not prove a bound on any signed curvature sector. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryNativeSignedLinearDrift (n : ℕ) (base : Offer) (q₀ : ℝ) (i : ℕ) (G : Graph) : ℝ :=
  ordinaryLiveMean (physicalCompleteOffers n)
    (fun _ S t=>ordinaryPrivateLinearJump n base q₀ S t) i G

theorem ordinary_native_negative_debit_eq (n : ℕ) (base : Offer) (q₀ : ℝ)
    (i : ℕ) (G : Graph) :
    ordinaryNativeNegativeDebit n base q₀ i G =
      max 0 (-ordinaryNativeSignedLinearDrift n base q₀ i G) := rfl

def ordinaryNativeGuardedDebit (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) (i : ℕ) : ℝ :=
  guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
    (ordinaryNativeNegativeDebit n base q₀ i) i 0 (physicalCompleteGraph n)

def ordinaryNativeDebitOn (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) (I : Finset ℕ) : ℝ :=
  ∑ i∈I,ordinaryNativeGuardedDebit n r a base q₀ i

/-- Endpoint branch passed by the signed owners. The lower bound is on
the exact entire true live-offer mean, before the physical guard, the
outer accepted prefix average, and the negative part. -/
def ordinaryNativeStepLower (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ)
    (i : ℕ) (B : ℝ) : Prop :=
  0≤B ∧ ∀ G : Graph,degreeGateStrongPrefix n r a i G →
    -B≤ordinaryNativeSignedLinearDrift n base q₀ i G

theorem ordinary_guarded_zero_score (T : Finset Offer) (good : ℕ→Graph→Prop)
    (n i : ℕ) (G : Graph) :
    guardedHostMean T good (fun _ : Graph=>(0:ℝ)) n i G=0 := by
  simpa only [zero_mul] using
    (guardedHostMean_mul T good (fun _ : Graph=>(1:ℝ)) 0 n i G)

theorem ordinary_native_guarded_debit_nonnegative (n r : ℕ) (a : ℝ) (base : Offer)
    (q₀ : ℝ) (i : ℕ) :
    0≤ordinaryNativeGuardedDebit n r a base q₀ i := by
  unfold ordinaryNativeGuardedDebit
  have h := guardedHostMean_mono (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
    (fun _ : Graph=>(0:ℝ)) (ordinaryNativeNegativeDebit n base q₀ i)
    (fun G=>by rw [ordinary_native_negative_debit_eq]; exact le_max_left _ _) i 0
    (physicalCompleteGraph n)
  rwa [ordinary_guarded_zero_score] at h

theorem ordinary_native_guarded_debit_le_of_step_lower (n r : ℕ) (a : ℝ) (base : Offer)
    (q₀ : ℝ) (i : ℕ) (B : ℝ) (hB : ordinaryNativeStepLower n r a base q₀ i B) :
    ordinaryNativeGuardedDebit n r a base q₀ i≤B := by
  obtain ⟨hB,hStep⟩ := hB
  unfold ordinaryNativeGuardedDebit
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
    (ordinaryNativeNegativeDebit n base q₀ i) (fun _=>B) i 0 (physicalCompleteGraph n) ?_).trans
      (degree_gate_guarded_mean_const_le _ _ B hB i 0 _)
  intro G hg
  rw [ordinary_native_negative_debit_eq]
  exact max_le hB (by linarith only [hStep G (by simpa only [Nat.zero_add] using hg)])

theorem ordinary_native_debit_on_nonnegative (n r : ℕ) (a : ℝ) (base : Offer)
    (q₀ : ℝ) (I : Finset ℕ) :
    0≤ordinaryNativeDebitOn n r a base q₀ I := by
  unfold ordinaryNativeDebitOn
  exact sum_nonneg (fun i _=>ordinary_native_guarded_debit_nonnegative n r a base q₀ i)

theorem ordinary_native_debit_on_le (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ)
    (I : Finset ℕ) (B : ℕ→ℝ) (hB : ∀ i∈I,ordinaryNativeStepLower n r a base q₀ i (B i)) :
    ordinaryNativeDebitOn n r a base q₀ I≤∑ i∈I,B i := by
  unfold ordinaryNativeDebitOn
  exact sum_le_sum (fun i hi=>ordinary_native_guarded_debit_le_of_step_lower n r a base q₀ i _ (hB i hi))

theorem ordinary_native_window_debit_eq_Ico (n r A : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) :
    ordinaryNativeWindowDebit n r A a base q₀=
      ordinaryNativeDebitOn n r a base q₀ (Ico A (lowerCommonSteps n)) := by
  classical
  have hPoint (i : ℕ) : guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
      (fun G=>if A ≤ i then ordinaryNativeNegativeDebit n base q₀ i G else 0) i 0
        (physicalCompleteGraph n) = if A ≤ i then ordinaryNativeGuardedDebit n r a base q₀ i else 0 := by
    by_cases hi : A ≤ i
    · simp only [ite_eq_left hi,ordinaryNativeGuardedDebit]
    · simp only [ite_eq_right hi,ordinary_guarded_zero_score]
  unfold ordinaryNativeWindowDebit ordinaryNativeDebitOn
  simp_rw [hPoint]
  rw [←Finset.sum_filter]
  apply sum_congr _ (fun _ _=>rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,and_comm]

theorem ordinary_native_accumulated_debit_eq_Ico (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) :
    ordinaryNativeAccumulatedDebit n r a base q₀=
      ordinaryNativeDebitOn n r a base q₀ (Ico 0 (lowerCommonSteps n)) := by
  have h : range (lowerCommonSteps n)=Ico 0 (lowerCommonSteps n) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_Ico,Nat.zero_le,true_and]
  unfold ordinaryNativeAccumulatedDebit ordinaryNativeDebitOn ordinaryNativeGuardedDebit
  rw [h]

theorem ordinary_native_debit_on_split (n r A J H : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ)
    (hAJ : A≤J) (hJH : J≤H) :
    ordinaryNativeDebitOn n r a base q₀ (Ico A H)=
      ordinaryNativeDebitOn n r a base q₀ (Ico A J)+
        ordinaryNativeDebitOn n r a base q₀ (Ico J H) := by
  unfold ordinaryNativeDebitOn
  exact (sum_Ico_consecutive (ordinaryNativeGuardedDebit n r a base q₀) hAJ hJH).symm

/-- Identical accepted trace, with cut bands [0,A), [A,J), [J,H).
The early debit is recorded, not assumed small. -/
theorem ordinary_native_accumulated_debit_split (n r A J : ℕ) (a : ℝ)
    (base : Offer) (q₀ : ℝ) (hAJ : A≤J) (hJH : J≤lowerCommonSteps n) :
    ordinaryNativeAccumulatedDebit n r a base q₀ =
      ordinaryNativeDebitOn n r a base q₀ (Ico 0 A)+
      (ordinaryNativeDebitOn n r a base q₀ (Ico A J)+
        ordinaryNativeDebitOn n r a base q₀ (Ico J (lowerCommonSteps n))) := by
  rw [ordinary_native_accumulated_debit_eq_Ico,
    ordinary_native_debit_on_split n r 0 A _ a base q₀ (Nat.zero_le _) (hAJ.trans hJH),
    ordinary_native_debit_on_split n r A J _ a base q₀ hAJ hJH]

theorem ordinary_native_window_debit_split (n r A J : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ)
    (hAJ : A≤J) (hJH : J≤lowerCommonSteps n) :
    ordinaryNativeWindowDebit n r A a base q₀ =
      ordinaryNativeDebitOn n r a base q₀ (Ico A J)+ordinaryNativeWindowDebit n r J a base q₀ := by
  rw [ordinary_native_window_debit_eq_Ico,ordinary_native_window_debit_eq_Ico,
    ordinary_native_debit_on_split n r A J _ a base q₀ hAJ hJH]

theorem ordinary_native_window_debit_le_two_actual_bands (n r A J : ℕ) (a : ℝ)
    (base : Offer) (q₀ : ℝ) (Bthick Bthin : ℕ→ℝ)
    (hAJ : A≤J) (hJH : J≤lowerCommonSteps n)
    (hThick : ∀ i∈Ico A J,ordinaryNativeStepLower n r a base q₀ i (Bthick i))
    (hThin : ∀ i∈Ico J (lowerCommonSteps n),ordinaryNativeStepLower n r a base q₀ i (Bthin i)) :
    ordinaryNativeWindowDebit n r A a base q₀≤
      (∑ i∈Ico A J,Bthick i)+(∑ i∈Ico J (lowerCommonSteps n),Bthin i) := by
  rw [ordinary_native_window_debit_split n r A J a base q₀ hAJ hJH,
    ordinary_native_window_debit_eq_Ico]
  exact add_le_add (ordinary_native_debit_on_le n r a base q₀ _ _ hThick)
    (ordinary_native_debit_on_le n r a base q₀ _ _ hThin)

theorem ordinary_native_accumulated_debit_le_bands_plus_unpaid_early
    (n r A J : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) (Bthick Bthin : ℕ→ℝ)
    (hAJ : A≤J) (hJH : J≤lowerCommonSteps n)
    (hThick : ∀ i∈Ico A J,ordinaryNativeStepLower n r a base q₀ i (Bthick i))
    (hThin : ∀ i∈Ico J (lowerCommonSteps n),ordinaryNativeStepLower n r a base q₀ i (Bthin i)) :
    ordinaryNativeAccumulatedDebit n r a base q₀ ≤
      ordinaryNativeDebitOn n r a base q₀ (Ico 0 A)+
      ((∑ i∈Ico A J,Bthick i)+(∑ i∈Ico J (lowerCommonSteps n),Bthin i)) := by
  rw [ordinary_native_accumulated_debit_split n r A J a base q₀ hAJ hJH]
  exact add_le_add_right (add_le_add (ordinary_native_debit_on_le n r a base q₀ _ _ hThick)
    (ordinary_native_debit_on_le n r a base q₀ _ _ hThin)) _

def ordinaryQuarterJoin (n : ℕ) : ℕ := actualCut (3/20:ℝ) n

theorem ordinary_actual_quarter_join_order (n : ℕ) (hn : 1≤n) :
    actualCut (1/4:ℝ) n≤ordinaryQuarterJoin n ∧ ordinaryQuarterJoin n≤lowerCommonSteps n := by
  unfold ordinaryQuarterJoin lowerCommonSteps
  exact ⟨degree_gate_actualCut_antitone_exponent n hn (by norm_num : (3/20:ℝ)≤1/4),
    degree_gate_actualCut_antitone_exponent n hn (by norm_num [sharedCutEta] : sharedCutEta≤(3/20:ℝ))⟩

#print axioms ordinary_native_guarded_debit_le_of_step_lower
#print axioms ordinary_native_accumulated_debit_split
#print axioms ordinary_native_window_debit_le_two_actual_bands
#print axioms ordinary_native_accumulated_debit_le_bands_plus_unpaid_early
#print axioms ordinary_actual_quarter_join_order
end
end JSP960.TrueFourCycle
