module

public import TrueFourCycleForwardNativeRosterMass
@[expose] public section

/-! The actual low-excess contribution to the forward cascade square
on the original two-world clock array at the accepted-step handoff.
The exceptional event is stated on the full raw array, not as
an auxiliary independence hypothesis. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def trueForwardLowGate {d : ℕ} {os : List Offer} {g : Graph} {label : Fin d ≃ OfferType os}
    {i : Fin d} (B : ℕ) (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (seen : Finset ℕ) (ξ : ℕ) (r : OfferType os×Bool→ℝ) : Prop :=
  Function.Injective r ∧ (∀ z,r z∈Icc (0:ℝ) 1) ∧
    (∀ right : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r right) k) ∧
    ∀ w, w.length≤2*k → ∀ W : NativeForwardWord os label i w,
      StrictMono (fun j => r (W.key j,false)) → W.namedActive g r →
      (W.extras B hinit k seen r).card≤ξ

def trueForwardEverFaces {d : ℕ} {os : List Offer} (g : Graph)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ) : Finset Edge :=
  usedDeleteFaces (actualActiveDeleteTrace (g.toFinset,g.toFinset)
    (trueResampleSchedule (fun j => (label j).val) i (nativeForwardClock label r)))

def forwardChargedInHost (g : Graph) (pivot : Offer) (w : List (ForwardArm×Offer)) :
    Finset (HostEdge g×HostEdge g) := by
  classical
  exact Finset.univ.filter (fun p => (p.1.val,p.2.val)∈forwardWordCharged pivot w)

set_option maxHeartbeats 1450000 in
theorem eventually_true_low_forward_square {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (os : List Offer) (hinit : ∀ T∈os,Eligible g T)
      (d : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d) (B k : ℕ) (seen : Finset ℕ) (ξ : ℕ),
      let x := (N:ℝ)
      let H := actualCut (1/10000000000:ℝ) N
      let m₀ := (N.choose 2:ℝ)
      let D := wheelCutDensity N m₀ H
      let β := (1+3*x^(-a/4))^2
      let ν : Measure (OfferType os×Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      g.Nodup → os.Nodup →
      (∀ t,Eligible g t → t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1 < e.2) →
      (∀ e∈g.toFinset,e.2 < N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) m₀ (x^(-a/4)) H g →
      faceEdges (label i).val⊆within seen g.toFinset →
      0<D → 8*Real.exp 1*D≤k → k≤B →
      ∀ (row : ℕ), (∀ e,(incidence os.toFinset e).card≤row) →
      (∑ p : HostEdge g×HostEdge g,
        (ν {r | trueForwardLowGate (label:=label) (i:=i) B hinit k seen ξ r ∧
          p.1.val∈trueForwardEverFaces g label i r ∧ p.2.val∈trueForwardEverFaces g label i r}).toReal) ≤
      9*(((38*ξ+1:ℕ):ℝ)*((2*k+1:ℕ):ℝ)^(38*ξ)*(1+2*D)^(38*ξ)*
        Real.exp (9*(row:ℝ)*(β*timeBudget D))) := by
  filter_upwards [eventually_native_forward_roster_mass ha haε] with N hBase
  intro g os hinit d label i B k seen ξ x H m₀ D β ν hG hO
    hPool hCanon hBound hRow hWheel hSeed hD hk hB row hr
  classical
  let pivot := (label i).val
  let f (n : ℕ) (w : List (ForwardArm×Offer)) (J : Finset (Fin n)) :=
    nativeWordRoster (label:=label) (i:=i) B hinit k seen ξ n w J
  let charge := forwardChargedInHost g pivot
  have hCard (w : List (ForwardArm×Offer)) : (charge w).card≤9 := by
    let v : HostEdge g×HostEdge g ↪ Edge×Edge := ⟨fun p => (p.1.val,p.2.val),fun p q h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
    have hSub : (charge w).map v⊆forwardWordCharged pivot w := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      exact (Finset.mem_filter.mp hp).2
    have h := Finset.card_le_card hSub
    rwa [Finset.card_map,forwardWordCharged_card] at h
  have hS : 0≤β*timeBudget D := by
    apply mul_nonneg (sq_nonneg _)
    unfold timeBudget
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure ν := by unfold ν PriorityClockLaw.clockMeasure; infer_instance
  refine bounded_forward_charged_second_moment ν os.toFinset pivot row (2*k) (38*ξ) 9 hr
    f charge _ hCard ?_ (1+2*D) (β*timeBudget D) (by linarith) hS ?_
  · intro p r hx
    obtain ⟨⟨hI,hU,hRaw,hLow⟩,h₁,h₂⟩ := hx
    obtain ⟨w,hLen,hP,hCharged,hN,hChron,hAway,hActive⟩ :=
      native_forward_charged_word label i r hI k (hRaw false) p.1.val p.2.val h₁ h₂
    let W : NativeForwardWord os label i w := ⟨hP,hN,hAway⟩
    have hA : W.namedActive g r := fun j => hActive _ (List.get_mem _ j)
    have hSorted : StrictMono (fun j => r (W.key j,false)) := by
      intro j l hj
      have h := (List.pairwise_iff_get.mp hChron) j l hj
      change nativeForwardPriority label i r false (W.key j).val <
        nativeForwardPriority label i r false (W.key l).val at h
      simpa only [nativeForwardPriority,forwardNamedPrio_on_type,Bool.false_and] using h
    have hE : r∈W.event B hinit k seen ξ :=
      ⟨hI,hU,hRaw,hSorted,hA,hLow w hLen W hSorted hA⟩
    obtain ⟨J,hJ,rJ⟩ : ∃ J∈forwardOmissionChoices w.length (38*ξ),
        r∈W.rosterEvent B hinit k seen ξ J := by
      simpa only [Set.mem_iUnion,exists_prop] using W.event_is_roster_cover B hinit hG hO k seen ξ hCanon hSeed hE
    refine ⟨w.length,hLen,w,hP,J,hJ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCharged⟩,?_⟩
    rw [show f w.length w J=W.rosterEvent B hinit k seen ξ J from
      W.rosterEvent_eq_nativeWordRoster B hinit k seen ξ J]
    exact rJ
  · intro n _ w _ J _
    exact hBase g os hinit d label i B k seen ξ n hPool hCanon hBound hRow hWheel hD hk hB w J

end
end JSP960.TrueFourCycle
