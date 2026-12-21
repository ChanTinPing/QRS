module

public import TrueFourCycleNativeTerminalLowOrOverflow
@[expose] public section

/-! Low-excess terminal discrepancies on the actual resampling pair:
only the winning word is required to have bounded excess. -/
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

def nativeTerminalClockGate {os : List Offer} (k : ℕ) (r : OfferType os×Bool→ℝ) : Prop :=
  Function.Injective r ∧ (∀ q,r q∈Icc (0:ℝ) 1) ∧
  ∀ pick : Offer→Fin 2,¬rawOfferWalkWithin os.toFinset (rawReplicaPriority os (nativeFin2Tape r) pick) k

def nativeTerminalLowPairEvent {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (B k ξ : ℕ) (p : HostEdge g×HostEdge g) : Set (OfferType os×Bool→ℝ) :=
  {r | nativeTerminalClockGate k r ∧ p.2.val∉forwardBadPartner os.toFinset p.1.val ∧
    nativeTerminalDiscrepant label i r p.1 ∧ nativeTerminalDiscrepant label i r p.2 ∧
    nativeTerminalFourExtra hinit label i B k p.1 p.2 r < ξ+2}

def nativeTerminalHighPairEvent {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (label : Fin d ≃ OfferType os) (i : Fin d)
    (B k ξ : ℕ) (p : HostEdge g×HostEdge g) : Set (OfferType os×Bool→ℝ) :=
  {r | nativeTerminalClockGate k r ∧ p.2.val∉forwardBadPartner os.toFinset p.1.val ∧
    nativeTerminalDiscrepant label i r p.1 ∧ nativeTerminalDiscrepant label i r p.2 ∧
    ξ+2 ≤ nativeTerminalFourExtra hinit label i B k p.1 p.2 r}

set_option maxHeartbeats 1450000 in
theorem eventually_native_terminal_low_pair_mass {a : ℝ} (ha : 0<a)
    (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Graph) (os : List Offer) (hinit : ∀ T∈os,Eligible g T)
      (d : ℕ) (label : Fin d ≃ OfferType os) (i : Fin d) (B k : ℕ) (ξ : ℕ),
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
      0<D → 8*Real.exp 1*D≤k → k≤B →
      ∀ (row : ℕ), (∀ e,(incidence os.toFinset e).card≤row) →
      (∑ p : HostEdge g×HostEdge g,
        (ν (nativeTerminalLowPairEvent hinit label i B k ξ p)).toReal) ≤
      9*(((38*ξ+1:ℕ):ℝ)*((2*k+1:ℕ):ℝ)^(38*ξ)*(1+2*D)^(38*ξ)*
        Real.exp (9*(row:ℝ)*(β*timeBudget D))) := by
  filter_upwards [eventually_native_forward_roster_mass ha haε] with N hBase
  intro g os hinit d label i B k ξ x H m₀ D β ν hG hO
    hPool hCanon hBound hRow hWheel hD hk hB row hr
  classical
  let seen := faceVerts (label i).val
  have hSeed := NativeForwardWord.actual_forward_seed_is_inside (label:=label) (i:=i) hinit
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
    obtain ⟨⟨hI,hU,hRaw⟩,hPair,h₁,h₂,hSmall⟩ := hx
    rcases native_terminal_two_discrepancies_low_or_overflow hinit hG hO hCanon label i r
      hI hU B k hRaw p.1 p.2 hPair h₁ h₂ ξ with hBig|⟨w,hLen,hCharged,W,hE⟩
    · omega
    have hP := W.inPool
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

