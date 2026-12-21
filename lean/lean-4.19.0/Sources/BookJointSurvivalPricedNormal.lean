module

public import BookJointSurvivalMixedSeries
@[expose] public section

/-! An actual normal outcome supplies its own finite code, while the
probability bound is about *every* tape satisfying that fixed code.
The formulation allows the common prefix event to discharge the
unit-clock singleton and pair calibration simultaneously. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity PhysicalInvocation
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq _

def BannedPrivateUpper (g : Graph) (os : List Offer) (B n : ℕ) (d eta : ℝ) (J : ℕ) : Prop :=
  ∀ ban : Finset Offer, (∀ e ∈ g.toFinset, (incidence ban e).card ≤ J) →
    let os' := trimOffers os ban
    (∀ e : HostEdge g, (callMass (rootCall (os := os') (L := B) () {e}) n 1).toReal ≤
      (1+eta)*benchmark d 1) ∧
    (∀ e f : HostEdge g, e ≠ f → ∀ T : Offer, T ∉ os'.toFinset →
      e.val ∈ faceEdges T → f.val ∈ faceEdges T → ∀ v ∈ Set.Icc (0:ℝ) 1,
      (callMass (rootCall (os := os') (L := B) () {e,f}) n v).toReal ≤ (1+eta)^2*weight d v)

set_option maxHeartbeats 1600000 in
theorem canonical_completed_priced_certificate
    {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}
    (hinit : ∀ T ∈ os, Eligible g T)
    (prio : Offer → ℝ) (hPrio : Function.Injective (fun z : OfferType os => prio z.val))
    (D : ℕ) (cs : List (Call Root g os B)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus)
    (hRootSeed : ∀ c ∈ cs, (physicalCall c).focus ⊆ seed)
    (hRootParent : ∀ c ∈ cs, (physicalCall c).parent = none)
    (hCompleteRoots : ∀ e ∈ seed, ∃ c ∈ cs, (physicalCall c).focus = {e} ∧
      (physicalCall c).parent = none)
    (hDistinct : (cs.map Call.root).Nodup)
    (hDepth : ∀ c ∈ cs, D + c.history.back.length ≤ B+1)
    (hRaw : ¬ rawOfferWalkWithin os.toFinset prio D)
    (hPass : (timedBook (fun o => prio o.2.val) catalog nextCall D 1 cs).2 = true)
    (offers : Finset Offer) (hO : ∀ T ∈ os, T ∈ offers)
    (a : ℕ) (hSparse : ∀ U, (within U seed).card ≤ a*U.card)
    (hInitial : seen.card ≤ 2*seed.card) {d eta : ℝ} (hd : 0 < d) (hEta : 0 ≤ eta)
    (hLocal : BannedPrivateUpper g os B D d eta (2+(4*a+24)*seed.card)) :
    let P₀ := actualPresentation Root g os B hinit
    let get : Address Root g os B → ℝ := prio ∘ P₀.kind
    let xs := (timedBook get catalog nextCall D 1 cs).1
    let hHost := fun T hT f hf => List.mem_toFinset.mpr
      ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    let H : Chronology P₀ seen xs := timedBook_safe P₀ get D 1 cs seen hRoots
    let V := H.birthLog P₀ hHost hCanon hSeed
    let M := V.repairMarks offers
    let r := seed.card
    let b := (V.retainedBirths M).card
    let j := V.extra.card
    let c := 2*a+12
    (∀ i, V.label i < n) → 0 < j → j ≤ r →
    ∃ (code : NumericShapeCode n r b j c) (G : LabelledPlane PhysicalShapeNode),
      decodeNumericShape seed seen code = some (G,V.extra,M) ∧
      (G.decodedScaffold seed V.extra).card = r+j+2*b ∧
      G.decodedScaffold seed V.extra ⊆ g.toFinset ∧
      decodedCertificateGood (g := g) (os := os) G seed M D B 1 prio ∧
      b ≤ (4*a+24)*j*D ∧
      (PriorityClockLaw.clockMeasure clockMeasure {x : OfferType os → ℝ |
        decodedCertificateGood (g := g) (os := os) G seed M D B 1 (physicalTapeExtend os x)}).toReal ≤
        ((1+eta)*benchmark d 1)^(r-(2*a+12)*j) * (1+2*d)^((8*a+48)*j) *
          ((((4*a+24)*j : ℕ) : ℝ)*((1+eta)^2*timeBudget d))^b/(b.factorial : ℝ) := by
  classical
  intro P₀ get xs hHost H V M r b j c hL hJ hJup
  have hNo (c : Call Root g os B) (_ : c ∈ cs) :
      ¬ RawReach (fun o => prio o.2.val) catalog nextCall D c 1 :=
    genuine_rawReach_excluded_by_offer_cap P₀ prio D c 1 hRaw
  obtain ⟨F,code,hF,hCode⟩ := V.actual_numeric_shape offers a hSparse hL hInitial hJ
  let G := F.mapNodes V.visibleShapeNode
  have hC : G.decodedScaffold seed V.extra = V.scaffold (V.retainedBirths M) V.extra :=
    V.decodedScaffold_eq M F V.extra hF
  have hCard : (G.decodedScaffold seed V.extra).card = r+j+2*b := by
    rw [hC,V.scaffold_exact_card _ Finset.Subset.rfl]
    rfl
  have hIn : G.decodedScaffold seed V.extra ⊆ g.toFinset := by
    rw [hC]
    exact V.scaffold_in_host _ Finset.Subset.rfl
  have hPref : (timedBook (fun o => prio o.2.val) catalog nextCall D 1 cs).1 = xs++[] :=
    (List.append_nil xs).symm
  have hOrd := canonical_decoded_clock_order hinit prio D 1 cs seed seen hCanon hSeed hEnabled
    hRoots hRootSeed hRootParent hPref offers hO F hF
  have hChecks := canonical_actual_decoded_checks hinit prio hPrio D 1 cs seed seen hCanon hSeed
    hEnabled hRoots hRootSeed hCompleteRoots hDistinct hDepth hNo hPass offers hO F hF
  let ty := actualBirthType hinit seen xs
  have hTy := canonical_actual_birth_verts hinit hHost H hCanon hSeed
  have hTyHost := actualBirthTypes_host P₀ H
  have hOrient := canonical_birthLog_ordered hinit hHost H hCanon hSeed
  have hDepthBound := V.total_retained_under_raw_offer_cap M ty hTy os.toFinset
    (fun i => List.mem_toFinset.mpr (hTyHost i)) prio
    ((V.shapeClockOrder_iff M F hF hOrient ty hTy prio).mp hOrd) D hRaw
  have hDB : b ≤ (4*a+24)*j*D := by
    have hM := V.repairMarks_card offers a hSparse
    change M.card ≤ (2*a+12)*j at hM
    refine hDepthBound.trans ?_
    exact Nat.mul_le_mul_right D (by
      have hm := Nat.mul_le_mul_left 2 hM
      calc
        2 * M.card ≤ 2 * ((2*a+12)*j) := hm
        _ = (4*a+24)*j := by ring)
  have hBan := V.shapeBan_eq M F hF hOrient ty hTy
  have hRow (e : Edge) (he : e ∈ g.toFinset) :
      (incidence G.shapeBan e).card ≤ 2+(4*a+24)*seed.card := by
    rw [hBan]
    exact (V.repair_banned_incidence_le offers ty hTy a hSparse e).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hJup) _)
  obtain ⟨hSingle,hPair⟩ := hLocal G.shapeBan hRow
  have hMass := V.actual_completed_mass_calibrated offers a hSparse F hF hOrient ty hTy
    (g := g) (os := os) rfl hTyHost B D hd hEta hSingle hPair
  exact ⟨code,G,hCode,hCard,hIn,⟨hOrd,hChecks⟩,hDB,hMass⟩


end JSP960.BookJointSurvival.Timeline

