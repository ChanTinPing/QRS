module

public import TrueFourCycleLongInjectiveJointGuard
public import TrueFourCycleSameMOrdinaryWindowActual
public import BookJointSurvivalSharedInducedGate
@[expose] public section

/-! Source-only. The new sharp guard is on the same true accepted
prefix as the existing ordinary-window statement, not an independent
random host. Reuse the moving sharp stripe and its integer-horizon union. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def ordinaryThickState (i : ℕ) (G : Graph) : TrackingState :=
  ⟨G,i,fun _=>0,fun _=>0⟩

def ordinaryThickBad (n i : ℕ) (G : Graph) : Prop :=
  longInjectiveDegreeBad n (ordinaryThickState i G) ∨ ¬longInjectiveStripe n (ordinaryThickState i G)

def ordinaryThickGood (n r : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  degreeGateStrongPrefix n r a i G ∧ ¬ordinaryThickBad n i G

/-- Same event cost at every deterministic accepted horizon ≤ the shared
cut. In particular the quarter cut adds no new independent guard draw. -/
theorem eventually_ordinary_actual_add_sharp_guard (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,∀ A≤lowerCommonSteps n,∀ r a,
      let T := physicalCompleteOffers n
      let G := physicalCompleteGraph n
      prob (actualRankLaw T) (fun z=>actualRankGate T A G (degreeGateStrongPrefix n r a) z &&
        !actualRankGate T A G (ordinaryThickGood n r a) z)≤3*(n:ℝ)^(-q) := by
  filter_upwards [eventually_longInjective_joint_guard_tail q hq] with n hTail
  intro A hA r a T G
  let H := sharedBFLH n
  let s := physicalCompleteTrackingState n
  let P (z : TrackingState) := longInjectiveDegreeBad n z ∨ ¬longInjectiveStripe n z
  let stop (z : TrackingState) := H≤z.index
  let base := degreeGateStrongPrefix n r a
  have hA' : A≤H := hA
  have hPred : (fun z : TrackingState=>ordinaryThickBad n z.index z.graph)=P := by
    funext z
    cases z
    rfl
  have hRaw := actual_rank_lost_guard_le_tracking T A G (completeInitial_nodup n)
    base (ordinaryThickBad n) (fun _=>0) (fun _=>0)
  change prob (actualRankLaw T) (fun z=>actualRankGate T A G base z &&
    !actualRankGate T A G (ordinaryThickGood n r a) z)≤
    trackingHit T ∅ (fun z=>¬base z.index z.graph) (fun z=>ordinaryThickBad n z.index z.graph) A s at hRaw
  rw [hPred] at hRaw
  have hMono := t4_trackingHit_stop_mono T ∅ (fun _=>False) (fun z=>¬base z.index z.graph) P A s
    (fun _ hz=>False.elim hz)
  have hStop : trackingHit T ∅ (fun _=>False) P A s=trackingHit T ∅ stop P A s :=
    trackingHit_stop_congr_until_cut T ∅ (fun _=>False) stop P (fun _=>True) H A s trivial
      (by simpa only [s,physicalCompleteTrackingState,Nat.zero_add] using hA')
      (fun _ _ _ _=>trivial) (fun z _ hz=>by simp [stop,not_le_of_gt hz])
  exact hRaw.trans ((hMono.trans_eq hStop).trans
    ((degree_gate_tracking_hit_horizon_mono T ∅ stop P A H hA' s).trans hTail))

/-- Matching sharp normalized degree and all-pair codegrees at a single
visited host.  The power in the refined stripe is kept explicit. -/
theorem ordinary_thick_sharp_host (n r i : ℕ) (a : ℝ) (hn : 12≤n) (G : Graph)
    (hGood : ordinaryThickGood n r a i G) :
    let p := sharedBFLp n i
    let h := sharedBFLD n i
    let δ := longInjectiveDelta n i
    (∀ u : Fin n, |(degree G u.val:ℝ)-((n:ℝ)-1)*p|≤128*(n:ℝ)*p*δ*Real.log (n:ℝ)) ∧
    (∀ u w : Fin n,u≠w → |signedSquare (prefixAdjacency G) u w-h|≤δ*h) := by
  intro p h δ
  let z := ordinaryThickState i G
  have hIdx : i≤sharedBFLH n := hGood.1.1.1.1.1
  have hOK : physicalCompleteStateOK n z := hGood.1.1.1.1.2.1
  have hP : 0<p := longInjective_density_pos hn hIdx
  have hStrip : longInjectiveStripe n z := not_not.mp (fun hb=>hGood.2 (Or.inr hb))
  refine ⟨?_,?_⟩
  · intro u
    have hDe : |(degree G u.val:ℝ)/p-((n-1:ℕ):ℝ)|≤longInjectiveDegreeThreshold n i :=
      le_of_not_ge (fun hB=>hGood.2 (Or.inl ⟨hIdx,u.val,mem_range.mpr u.isLt,hB⟩))
    have hn1 : 1 ≤ n := by omega
    have hCast : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hCast] at hDe
    have H := mul_le_mul_of_nonneg_right hDe hP.le
    have E : ((degree G u.val:ℝ)/p-((n:ℝ)-1))*p=(degree G u.val:ℝ)-((n:ℝ)-1)*p := by
      rw [sub_mul, div_mul_cancel₀ _ hP.ne']
    have hAbs : |((degree G u.val:ℝ)/p-((n:ℝ)-1))*p| =
        |(degree G u.val:ℝ)/p-((n:ℝ)-1)| * p := by
      rw [abs_mul, abs_of_nonneg hP.le]
    rw [←hAbs,E] at H
    unfold longInjectiveDegreeThreshold at H
    change _≤128*(n:ℝ)*p*δ*Real.log (n:ℝ)
    exact H.trans_eq (by unfold δ; ring)
  · intro u w huv
    rw [prefixAdjacency_square G huv]
    exact longInjective_actual_all_pair hn z hIdx hOK hStrip u w huv

#print axioms eventually_ordinary_actual_add_sharp_guard
#print axioms ordinary_thick_sharp_host
end
end JSP960.TrueFourCycle
